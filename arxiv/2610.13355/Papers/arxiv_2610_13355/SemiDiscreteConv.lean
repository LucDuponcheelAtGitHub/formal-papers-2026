module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.SemiDiscrete
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Discrete Operator Error, Transport Lemma, and Convergence

Formalizes Proposition 3.13 (unweighted and partial-area-weighted discretization error bounds),
Lemma 3.14 ($C^1$ discrete trajectory transport), a reusable Volterra-Grönwall semi-discrete
convergence engine, and Theorem 3.15 (convergence and $O(\kappa)$ rates in $C^1$ and reduced
$C^0$ norms) from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the
Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage
Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- Prop 3.13 (`discrRhsBeta`, `discrRhsAlpha`, `weightedDiscrRhsAlpha`):
  `norm_contOperator_sub_embed_discrOperator_le`, `norm_contOperator_historyShift_sub_embed_le`,
  `norm_contOperator_sub_embed_discrWeightedOperator_le`,
  `norm_contOperator_historyShift_sub_embed_weighted_le`.
- Lemma 3.14: `embedOpC1`, `embedOpProdC1`, `embedOpC1_ftc`,
  `isReducedMemorySol_embedOpProdC1_iff`.
- Grönwall engine: `norm_reduced_sub_embed_le_of_discrRhsErr`,
  `norm_reduced_c0_sub_embed_le_of_discrRhsErr`, `norm_c1_sub_embed_le_of_discrRhsErr`,
  `tendsto_c1_sub_embed_of_discrRhsErr`, `isBigO_c1_sub_embed_of_discrRhsErr`.
- Thm 3.15: `tendsto_semiDiscreteSol_c1`, `isBigO_semiDiscreteSol_c1`,
  `tendsto_semiDiscreteReducedSol_c0`, `isBigO_semiDiscreteReducedSol_c0`,
  `tendsto_weightedSemiDiscreteSol_c1`, `isBigO_weightedSemiDiscreteSol_c1`.

## Source correspondence

- Discretization error (`\label{prop:discrrhserr}`): `cnt/semidiscr.tex`, lines 386–456.
- Transport lemma (`\label{lemm:transport}`, `\label{eqn:transp2}`): `cnt/semidiscr.tex`, 461–473.
- Semi-discrete convergence (`\label{theo:convsemidiscr}`): `cnt/semidiscr.tex`, lines 477–569.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Discretization Error Bounds for the Non-Local Operator -/

section RhsError

private theorem tendsto_const_mul_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun κ : ℝ ↦ c * κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
    (by simp)

/-- Lipschitz feedback constant $\beta = L_F$ in the semi-discrete operator error bound. -/
noncomputable def discrRhsBeta (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) : ℝ :=
  contLipConst d th ω
/-- Explicit formula for `discrRhsBeta`. -/
theorem discrRhsBeta_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    discrRhsBeta d th ω = contLipConst d th ω := by rfl
/-- Non-negativity of `discrRhsBeta` for any integrable kernel $\omega$. -/
theorem discrRhsBeta_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) : 0 ≤ discrRhsBeta d th ω := contLipConst_nonneg th hω
/-- Strict positivity of `discrRhsBeta` when $d \ge 1$ and $\mathcal{L}(\omega) > 0$. -/
theorem discrRhsBeta_pos {d : ℕ} [NeZero d] (th : StretchThresholds) {ω : ℝ → ℝ}
    (hL : 0 < kernelConstL d ω) : 0 < discrRhsBeta d th ω := by
  rw [discrRhsBeta_def, contLipConst_def]; have := constitutiveLipConst_pos th
  have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have := forceScalarMax_pos th; have := th.sNeg1_add_one_pos; positivity

private noncomputable def discrRhsGeomConst (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) : ℝ :=
  (2 * forceScalarMax th * Real.sqrt d + (constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
    forceScalarMax th * constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
    forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1)))) * kernelConstL d ω
private theorem discrRhsGeomConst_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) : 0 ≤ discrRhsGeomConst d th ω := by
  have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
  have := th.sNeg1_add_one_pos; have := th.sPos1_add_two_pos; have := kernelConstL_nonneg hω
  dsimp [discrRhsGeomConst]; positivity

/-- Linear-in-$\kappa$ constant $C_\alpha$ in the unweighted operator error bound. -/
noncomputable def discrRhsAlphaConst (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) : ℝ :=
  forceScalarMax th * discrWeightErrConst d ω + discrRhsGeomConst d th ω
/-- Explicit formula for `discrRhsAlphaConst`. -/
theorem discrRhsAlphaConst_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    discrRhsAlphaConst d th ω = forceScalarMax th * discrWeightErrConst d ω +
      (2 * forceScalarMax th * Real.sqrt d + (constitutiveLipConst th * Real.sqrt d *
        (th.sPos1 + 2) + forceScalarMax th * constitutiveLipConst th * Real.sqrt d *
        (th.sPos1 + 2) + forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1)))) *
        kernelConstL d ω := by rw [discrRhsAlphaConst, discrRhsGeomConst]
/-- Non-negativity of `discrRhsAlphaConst` for any integrable kernel $\omega$. -/
theorem discrRhsAlphaConst_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) : 0 ≤ discrRhsAlphaConst d th ω :=
  add_nonneg (mul_nonneg (forceScalarMax_pos th).le (discrWeightErrConst_nonneg d hω))
    (discrRhsGeomConst_nonneg th hω)
/-- Spatial consistency term $\alpha_\kappa = C_\alpha \kappa$ in the unweighted error bound. -/
noncomputable def discrRhsAlpha (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) (κ : ℝ) : ℝ :=
  discrRhsAlphaConst d th ω * κ
/-- Explicit formula for `discrRhsAlpha`. -/
theorem discrRhsAlpha_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) (κ : ℝ) :
    discrRhsAlpha d th ω κ = discrRhsAlphaConst d th ω * κ := by rfl
/-- Non-negativity of `discrRhsAlpha d th ω κ` for $\kappa \ge 0$. -/
theorem discrRhsAlpha_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ discrRhsAlpha d th ω κ :=
  mul_nonneg (discrRhsAlphaConst_nonneg th hω) hκ
/-- Vanishing $\alpha_\kappa \to 0$ as $\kappa \to 0^+$. -/
theorem tendsto_discrRhsAlpha (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    Tendsto (discrRhsAlpha d th ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [funext (discrRhsAlpha_def d th ω)]; exact tendsto_const_mul_nhdsWithin_zero _
/-- Linear asymptotic rate $\alpha_\kappa = O(\kappa)$ as $\kappa \to 0^+$. -/
theorem isBigO_discrRhsAlpha (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    discrRhsAlpha d th ω =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  rw [funext (discrRhsAlpha_def d th ω)]; exact (isBigO_refl id _).const_mul_left _

/-- Linear-in-$\kappa$ constant $C_\alpha^{\mathrm{quad}}$ in the weighted error bound. -/
noncomputable def weightedDiscrRhsAlphaConst (d : ℕ) (th : StretchThresholds) (δ : ℝ)
    (ω : ℝ → ℝ) : ℝ :=
  forceScalarMax th * weightedDiscrWeightErrConst d δ ω + discrRhsGeomConst d th ω
/-- Explicit formula for `weightedDiscrRhsAlphaConst`. -/
theorem weightedDiscrRhsAlphaConst_def (d : ℕ) (th : StretchThresholds) (δ : ℝ) (ω : ℝ → ℝ) :
    weightedDiscrRhsAlphaConst d th δ ω = forceScalarMax th * weightedDiscrWeightErrConst d δ ω +
      (2 * forceScalarMax th * Real.sqrt d + (constitutiveLipConst th * Real.sqrt d *
        (th.sPos1 + 2) + forceScalarMax th * constitutiveLipConst th * Real.sqrt d *
        (th.sPos1 + 2) + forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1)))) *
        kernelConstL d ω := by rw [weightedDiscrRhsAlphaConst, discrRhsGeomConst]
/-- Non-negativity of `weightedDiscrRhsAlphaConst` for any convergent kernel. -/
theorem weightedDiscrRhsAlphaConst_nonneg {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) : 0 ≤ weightedDiscrRhsAlphaConst d th δ ω :=
  add_nonneg (mul_nonneg (forceScalarMax_pos th).le (weightedDiscrWeightErrConst_nonneg d hω))
    (discrRhsGeomConst_nonneg th hω.toIsKernelIntegrable)
/-- Spatial consistency term $\alpha_\kappa^{\mathrm{quad}}$ in the weighted error bound. -/
noncomputable def weightedDiscrRhsAlpha (d : ℕ) (th : StretchThresholds) (δ : ℝ) (ω : ℝ → ℝ)
    (κ : ℝ) : ℝ := weightedDiscrRhsAlphaConst d th δ ω * κ
/-- Explicit formula for `weightedDiscrRhsAlpha`. -/
theorem weightedDiscrRhsAlpha_def (d : ℕ) (th : StretchThresholds) (δ : ℝ) (ω : ℝ → ℝ) (κ : ℝ) :
    weightedDiscrRhsAlpha d th δ ω κ = weightedDiscrRhsAlphaConst d th δ ω * κ := by rfl
/-- Non-negativity of `weightedDiscrRhsAlpha d th δ ω κ` for $\kappa \ge 0$. -/
theorem weightedDiscrRhsAlpha_nonneg {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ weightedDiscrRhsAlpha d th δ ω κ :=
  mul_nonneg (weightedDiscrRhsAlphaConst_nonneg th hω) hκ
/-- Vanishing $\alpha_\kappa^{\mathrm{quad}} \to 0$ as $\kappa \to 0^+$. -/
theorem tendsto_weightedDiscrRhsAlpha (d : ℕ) (th : StretchThresholds) (δ : ℝ) (ω : ℝ → ℝ) :
    Tendsto (weightedDiscrRhsAlpha d th δ ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [funext (weightedDiscrRhsAlpha_def d th δ ω)]; exact tendsto_const_mul_nhdsWithin_zero _
/-- Linear asymptotic rate $\alpha_\kappa^{\mathrm{quad}} = O(\kappa)$ as $\kappa \to 0^+$. -/
theorem isBigO_weightedDiscrRhsAlpha (d : ℕ) (th : StretchThresholds) (δ : ℝ) (ω : ℝ → ℝ) :
    weightedDiscrRhsAlpha d th δ ω =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  rw [funext (weightedDiscrRhsAlpha_def d th δ ω)]; exact (isBigO_refl id _).const_mul_left _

private theorem gridElem_sub {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) : gridElem Ω κ o i ⊆ Ω :=
  gridElem_def Ω κ o i ▸ Set.inter_subset_left
private theorem gridElem_cube {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) : gridElem Ω κ o i ⊆ gridCube κ o i :=
  gridElem_def Ω κ o i ▸ Set.inter_subset_right
private theorem mp_sub_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) volume volume := by
  simpa only [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-x)

private noncomputable def discrGenOp {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ_bdd : Bornology.IsBounded Ω} {κ : ℝ}
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 • ((W i.1 j.1 * forceScalar th
    (discrStretch (u_vec ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) * damageFunc th
    (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)) •
    discrDir (u_vec ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j)

private theorem norm_diag_cell_le {d : ℕ} [NeZero d] (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {hΩ_bdd : Bornology.IsBounded Ω} {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1)
    (hcont_int : IntegrableOn (fun x' ↦ contForceDensity th ω u x' x) Ω) :
    ‖∫ x' in gridElem Ω κ o i.1, contForceDensity th ω u x' x‖ ≤
      2 * forceScalarMax th * Real.sqrt d * kernelConstL d ω * κ := by
  have hpos : 0 < Real.sqrt d * κ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) hκ
  have hsub : gridElem Ω κ o i.1 ⊆ Metric.ball x (2 * Real.sqrt d * κ) := fun x' hx' ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have := norm_sub_le_sqrt_mul_add_gridCenter hκ (gridElem_cube Ω κ o i.1 hx)
      (gridElem_cube Ω κ o i.1 hx')
    rw [sub_self, norm_zero, add_zero] at this; linarith
  have hint : IntegrableOn (fun x' ↦ forceScalarMax th * ω ‖x' - x‖)
      (Metric.ball x (2 * Real.sqrt d * κ)) :=
    (integrableOn_ball_center_kernel hω.toIsKernelIntegrable x _).const_mul (forceScalarMax th)
  have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x := ae_iff.mpr (by simp)
  refine (norm_integral_le_integral_norm _).trans (((integral_mono_ae
    (hcont_int.mono_set (gridElem_sub Ω κ o i.1)).norm (hint.mono_set hsub)
    ((ae_restrict_of_ae hne).mono fun x' hne' ↦ (norm_contForceDensity_le_of_ne th
      hω.toIsKernelIntegrable u hne').trans_eq (mul_comm _ _))).trans
    (setIntegral_mono_set hint (ae_restrict_of_ae (hne.mono fun _ h ↦ mul_nonneg
      (forceScalarMax_pos th).le (hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr h)))))
      hsub.eventuallySubset)).trans ?_)
  rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left (setIntegral_ball_center_kernel_le
    hω.toIsKernelIntegrable x (by linarith)) (forceScalarMax_pos th).le).trans_eq (by ring)

private theorem norm_contOperator_sub_embed_discrGen_le {d : ℕ} (hd : 2 ≤ d)
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω) {T : ℝ}
    (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) {D : ℝ} (hD_nn : 0 ≤ D)
    (hW_err : ∀ (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ gridElem Ω κ o i.1 →
      ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1, |W i.1 j.1 - ω ‖x' - x‖| ≤ D)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    ‖contOperator th hω.toIsAdmissibleKernel hT Ω u -
        embedOp hΩ_meas hΩ_bdd hκ o (discrGenOp hT.le th hκ o W u_vec)‖ ≤
      discrRhsBeta d th ω * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
        (forceScalarMax th * D + discrRhsGeomConst d th ω * κ) := by
  have : NeZero d := ⟨by omega⟩; have := constitutiveLipConst_pos th
  have := forceScalarMax_pos th; have hs1 := th.sNeg1_add_one_pos; have := th.sPos1_add_two_pos
  let v₀ := u_vec ⟨0, neg_nonpos.mpr hT.le, le_rfl⟩; let u₀ := contEvalZero u
  let E := ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖
  let F_disc := discrGenOp hT.le th hκ o W u_vec
  let RHS := discrRhsBeta d th ω * E + (forceScalarMax th * D + discrRhsGeomConst d th ω * κ)
  have hRHS_nn : 0 ≤ RHS := by
    have := discrRhsBeta_nonneg th hω.toIsKernelIntegrable
    have := discrRhsGeomConst_nonneg th hω.toIsKernelIntegrable; positivity
  have huv0_ae : ∀ᵐ y ∂volume.restrict Ω,
      ‖(embedOp hΩ_meas hΩ_bdd hκ o v₀ : _ → _) y - (u₀ : _ → _) y‖ ≤ E := by
    have heq : embedOp hΩ_meas hΩ_bdd hκ o v₀ - u₀ =
        contEvalZero (embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u) := by
      rw [contEvalZero_sub, contEvalZero_of_nonneg hT.le, embedOpC0Hist_apply]
    filter_upwards [Lp.coeFn_sub (embedOp hΩ_meas hΩ_bdd hκ o v₀) u₀,
      Lp.ae_norm_le_norm_top (embedOp hΩ_meas hΩ_bdd hκ o v₀ - u₀)] with y hsub hle
    rw [← Pi.sub_apply, ← hsub]; exact hle.trans (heq ▸ norm_contEvalZero_le _)
  have hU_ae : (⋃ j : ActiveIndex hΩ_bdd hκ o, gridElem Ω κ o j.1) =ᵐ[volume] Ω := by
    have hm := (ae_restrict_iff' hΩ_meas).mp (ae_mem_activeFinset_of_mem hΩ_meas hΩ_bdd hκ o)
    refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun
      (j : ActiveIndex hΩ_bdd hκ o) ↦ gridElem_sub Ω κ o j.1), measure_empty], ?_⟩
    rw [ae_iff] at hm; convert hm using 2; ext x; simp
  let C_E := 2 * Real.sqrt d * (constitutiveLipConst th +
    forceScalarMax th * constitutiveLipConst th + 2 * forceScalarMax th / (th.sNeg1 + 1))
  let C_κ := constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
    forceScalarMax th * constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
    forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1))
  have hcell : ∀ i : ActiveIndex hΩ_bdd hκ o, ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      ‖(contOperator th hω.toIsAdmissibleKernel hT Ω u : _ → _) x -
        (embedOp hΩ_meas hΩ_bdd hκ o F_disc : _ → _) x‖ ≤ RHS := by
    intro i
    have hr_i := Measure.restrict_mono (gridElem_sub Ω κ o i.1) (le_rfl : volume ≤ volume)
    filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1),
      MeasureTheory.ae_mono hr_i (contOperator_ae_eq th hω.toIsAdmissibleKernel hT Ω u),
      MeasureTheory.ae_mono hr_i (integrableOn_contForceDensity th hω.toIsAdmissibleKernel u),
      MeasureTheory.ae_mono hr_i huv0_ae, embedOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o v₀ i,
      embedOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o F_disc i, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr
        fun (hne : j ≠ i) ↦ abs_min_jointHistStretch_sub_discr_le hT hΩ_meas th u u_vec
          (j := j) (i := i) hne.symm] with x hx hcont_eq hcont_int hx_E hx_v₀ hx_F hj_hist
    let f_d (j : ActiveIndex hΩ_bdd hκ o) : Fin d → ℝ := (forceScalar th (discrStretch v₀ i j) *
      damageFunc th (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)) • discrDir v₀ i j
    have hfd_norm : ∀ j, ‖f_d j‖ ≤ forceScalarMax th := fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul (abs_damageFunc_le_one th _)
        (discrDir_def v₀ i j ▸ norm_vecDir_le_one _ _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)) (abs_nonneg _)).trans (by simpa using abs_forceScalar_le th _)
    rw [hcont_eq, hx_F, setIntegral_congr_set hU_ae.symm, show
      (⋃ j : ActiveIndex hΩ_bdd hκ o, gridElem Ω κ o j.1) =
        ⋃ j ∈ (Finset.univ : Finset (ActiveIndex hΩ_bdd hκ o)), gridElem Ω κ o j.1 by simp,
      integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j.1)
        (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o fun h ↦ hjk (Subtype.ext h))
        (fun j _ ↦ hcont_int.mono_set (gridElem_sub Ω κ o j.1)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), show F_disc i = ∑ j ∈ Finset.univ.erase i,
        ∫ _ in gridElem Ω κ o j.1, (W i.1 j.1 • f_d j) from (by
          dsimp [F_disc, discrGenOp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [setIntegral_const, ← elemVol_def]; congr 1; dsimp [f_d]; rw [smul_smul, mul_assoc]),
      add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ (integral_sub
        (hcont_int.mono_set (gridElem_sub Ω κ o j.1)) (integrableOn_const
          (hs := volume_gridElem_ne_top Ω κ o j.1) (hC := ENNReal.coe_ne_top))).symm]
    have hint_full : Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - x‖) :=
      (mp_sub_right x).integrable_comp_of_integrable hω.integrable
    have hoff_j : ∀ j ∈ Finset.univ.erase i,
        ‖∫ x' in gridElem Ω κ o j.1, (contForceDensity th ω u x' x - W i.1 j.1 • f_d j)‖ ≤
          forceScalarMax th * (∫ x' in gridElem Ω κ o j.1, |W i.1 j.1 - ω ‖x' - x‖|) +
            (C_E * E + C_κ * κ) * (∫ x' in gridElem Ω κ o j.1, ω ‖x' - x‖ / ‖x' - x‖) := by
      intro j hj; have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hdx_d : gridCenter κ o j.1 - gridCenter κ o i.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hne
        (Subtype.ext (by by_contra hij; linarith [norm_gridCenter_ge_of_ne hκ o (Ne.symm hij),
          show ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ = 0 by simp [h]]))
      have hint_W : IntegrableOn (fun x' ↦ |W i.1 j.1 - ω ‖x' - x‖|) (gridElem Ω κ o j.1) :=
        ((integrableOn_const (hs := volume_gridElem_ne_top Ω κ o j.1) (hC := ENNReal.coe_ne_top
          (r := ‖W i.1 j.1‖₊))).sub ((integrableOn_ball_center_kernel hω.toIsKernelIntegrable x
          (Real.sqrt d * κ + ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ + 1)).mono_set
          fun y hy ↦ by
            rw [Metric.mem_ball, dist_eq_norm]
            linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ (gridElem_cube Ω κ o i.1 hx)
              (gridElem_cube Ω κ o j.1 hy)])).norm
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae ((hcont_int.mono_set
        (gridElem_sub Ω κ o j.1) |>.sub (integrableOn_const (hs := volume_gridElem_ne_top Ω κ o
        j.1) (hC := ENNReal.coe_ne_top))).norm) ((hint_W.const_mul (forceScalarMax th)).add
        (hint_full.integrableOn.const_mul (C_E * E + C_κ * κ))) ?_).trans_eq ?_)
      · filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o j.1),
          MeasureTheory.ae_mono (Measure.restrict_mono (gridElem_sub Ω κ o j.1) le_rfl) huv0_ae,
          embedOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o v₀ j, hj_hist j hne]
          with x' hx' hx'_E hx'_v₀ hmin_x'
        have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr fun h ↦ Set.disjoint_left.mp
          (pairwise_disjoint_gridElem Ω hκ o fun hij ↦ hne (Subtype.ext hij)) hx' (h.symm ▸ hx)
        have hdx_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr hdx_c
        let f_c : Fin d → ℝ := (forceScalar th (bondStretch u₀ x' x) *
          damageFunc th (jointHistStretch u x' x)) • bondDir u₀ x' x
        have hdecomp : contForceDensity th ω u x' x - W i.1 j.1 • f_d j =
            (ω ‖x' - x‖ - W i.1 j.1) • f_d j + ω ‖x' - x‖ • (f_c - f_d j) := by
          rw [show contForceDensity th ω u x' x = ω ‖x' - x‖ • f_c by
            simp only [contForceDensity_def, bondForceDensity_def, f_c, u₀, mul_smul],
            sub_smul, smul_sub]; abel
        have hdu : ‖((u₀ : _ → _) x' - (u₀ : _ → _) x) - (v₀ j - v₀ i)‖ ≤ 2 * E := by
          rw [sub_sub_sub_comm]; refine (norm_sub_le _ _).trans ?_
          linarith [show ‖(u₀ : _ → _) x' - v₀ j‖ ≤ E by rw [norm_sub_rev, ← hx'_v₀]; exact hx'_E,
            show ‖(u₀ : _ → _) x - v₀ i‖ ≤ E by rw [norm_sub_rev, ← hx_v₀]; exact hx_E]
        have hgeom' := norm_ofLp_gridCenter_sub_le hκ (gridElem_cube Ω κ o i.1 hx)
          (gridElem_cube Ω κ o j.1 hx')
        have hgeom : ‖WithLp.ofLp ((x' - x) - (gridCenter κ o j.1 - gridCenter κ o i.1))‖ ≤ κ :=
          by rw [← norm_neg]; convert hgeom' using 2; ext m; simp; ring
        have hbf := norm_bondForceTerm_sub_le th (du₁ := (u₀ : _ → _) x' - (u₀ : _ → _) x)
          (du₂ := v₀ j - v₀ i) hdx_c hdx_d (jointHistStretch u x' x)
          (discrSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)
        simp only [← bondStretch_def, ← discrStretch_def, ← bondDir_def, ← discrDir_def] at hbf
        have hbf' : ‖f_c - f_d j‖ ≤ (C_E * E + C_κ * κ) / ‖x' - x‖ := by
          have hmin := hmin_x'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hgeom' th.sPos1_add_two_pos.le)) (by positivity))
          refine (hbf.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hdu
            (mul_le_mul_of_nonneg_left hgeom th.sPos1_add_two_pos.le)) (by positivity))
            (mul_le_mul_of_nonneg_left hmin (by positivity)))
            (mul_le_mul_of_nonneg_left (add_le_add hdu hgeom) (by positivity)))).trans_eq ?_
          dsimp [C_E, C_κ]; field_simp [hdx_pos.ne', hs1.ne']; ring
        refine (hdecomp ▸ norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left (hfd_norm j) (abs_nonneg _)).trans_eq (mul_comm _ _)
        · rw [norm_smul, Real.norm_of_nonneg (hω.nonneg _ hdx_pos)]
          exact (mul_le_mul_of_nonneg_left hbf' (hω.nonneg _ hdx_pos)).trans_eq (by ring)
      · simp only [Pi.add_apply, integral_add (hint_W.const_mul _)
          (hint_full.integrableOn.const_mul _), integral_const_mul]
    have hsum_div : (∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, ω ‖x' - x‖ / ‖x' - x‖) ≤ kernelConstL d ω := by
      rw [sum_erase_activeIndex hΩ_bdd hκ o i
        (fun j : Fin d → ℤ ↦ ∫ x' in gridElem Ω κ o j, ω ‖x' - x‖ / ‖x' - x‖),
        ← integral_biUnion_finset _ (fun j _ ↦
        measurableSet_gridElem hΩ_meas κ o j) (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω
        hκ o hjk) (fun _ _ ↦ hint_full.integrableOn)]
      refine (setIntegral_le_integral hint_full ((ae_iff.mpr (by simp) : ∀ᵐ x' :
          EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x).mono fun x' hx' ↦ div_nonneg (hω.nonneg _
          (norm_pos_iff.mpr (sub_ne_zero.mpr hx'))) (norm_nonneg _))).trans_eq ?_
      rw [kernelConstL_def]; exact (mp_sub_right x).integral_comp
        (Homeomorph.subRight x).measurableEmbedding (fun ζ ↦ ω ‖ζ‖ / ‖ζ‖)
    refine (norm_add_le _ _).trans ((add_le_add (norm_diag_cell_le th hω hκ o u i hx hcont_int)
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum hoff_j).trans (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hW_err i hx) (forceScalarMax_pos th).le)
          (mul_le_mul_of_nonneg_left hsum_div (by positivity)))))).trans_eq ?_)
    dsimp [RHS, discrRhsBeta, discrRhsGeomConst, C_E, C_κ]; rw [contLipConst_def]; ring
  refine Lp.norm_top_le_of_ae_bound hRHS_nn ?_
  filter_upwards [Lp.coeFn_sub (contOperator th hω.toIsAdmissibleKernel hT Ω u)
      (embedOp hΩ_meas hΩ_bdd hκ o F_disc), ae_mem_activeFinset_of_mem hΩ_meas hΩ_bdd hκ o,
    ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ (ae_restrict_iff'
      (measurableSet_gridElem hΩ_meas κ o i.1)).mp (hcell i))] with x hsub ⟨i, hxi⟩ hle
  rw [hsub, Pi.sub_apply]; exact hle i hxi

/-- History-shift norm bound between an embedded discrete trajectory and a continuous trajectory on
$[0, T]$. -/
theorem norm_historyShift_embed_sub_le {d : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u_vec : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T (historyShift u_vec t) - historyShift u t‖ ≤
      sSup ((fun s : Set.Icc (0 : ℝ) T ↦
        ‖u s - embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)‖) '' {s | s.1 ≤ t.1}) := by
  have hS_bdd : BddAbove ((fun s : Set.Icc (0 : ℝ) T ↦
      ‖u s - embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)‖) '' {s | s.1 ≤ t.1}) :=
    ⟨‖u - embedOpC0 hΩ_meas hΩ_bdd hκ o T u_vec‖, by
      rintro _ ⟨s, _, rfl⟩; simpa [ContinuousMap.sub_apply, embedOpC0_apply] using
        ContinuousMap.norm_coe_le_norm (u - embedOpC0 hΩ_meas hΩ_bdd hκ o T u_vec) s⟩
  let K_c : C(DiscrSpace hΩ_bdd hκ o, SpatialLp d Ω) :=
    ⟨embedOp hΩ_meas hΩ_bdd hκ o, (embedOp hΩ_meas hΩ_bdd hκ o).continuous⟩
  rw [show embedOpC0Hist hΩ_meas hΩ_bdd hκ o T (historyShift u_vec t) =
      K_c.comp (historyShift u_vec t) from ContinuousMap.ext fun _ ↦ embedOpC0Hist_apply ..,
    ContinuousLinearMap.comp_historyShift, ← show historyShift
      (embedOpC0 hΩ_meas hΩ_bdd hκ o T u_vec) t = historyShift (K_c.comp u_vec) t from congrArg
      (fun f ↦ historyShift f t) (ContinuousMap.ext fun _ ↦ embedOpC0_apply ..),
    ← historyShift_sub]
  refine norm_historyShift_le_of_prefix _ t
    ((norm_nonneg _).trans (le_csSup hS_bdd ⟨t, (le_rfl : t.1 ≤ t.1), rfl⟩)) fun s hs ↦ ?_
  rw [ContinuousMap.sub_apply, embedOpC0_apply, norm_sub_rev]; exact le_csSup hS_bdd ⟨s, hs, rfl⟩

section Prop313

variable {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
  (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
  (o : EuclideanSpace ℝ (Fin d))
include hd

/-- Discretization error bound on memory trajectories in $C^0([-T, 0], \cdot)$ for $d \ge 2$ and
$\kappa > 0$. -/
theorem norm_contOperator_sub_embed_discrOperator_le
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    ‖contOperator th hω.toIsAdmissibleKernel hT Ω u - embedOp hΩ_meas hΩ_bdd hκ o
        (discrOperator hT.le th ω hΩ_bdd hκ o (LinftyPtw.ofContinuousMapCLM u_vec))‖ ≤
      discrRhsBeta d th ω * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
        discrRhsAlpha d th ω κ := by
  have hop : discrOperator hT.le th ω hΩ_bdd hκ o (LinftyPtw.ofContinuousMapCLM u_vec) =
      discrGenOp hT.le th hκ o (fun i j ↦ ω ‖gridCenter κ o j - gridCenter κ o i‖) u_vec :=
    funext fun _ ↦ funext fun _ ↦ by
      simp [discrOperator_apply, discrBondForce_def, LinftyPtw.ofContinuousMapCLM_apply,
        discrGenOp]
  rw [hop]; refine (norm_contOperator_sub_embed_discrGen_le hd th hω hT hΩ_meas hΩ_bdd hκ o
    (fun i j ↦ ω ‖gridCenter κ o j - gridCenter κ o i‖)
    (discrWeightErr_nonneg d hω.toIsKernelIntegrable hκ.le) (fun i _ hx ↦
      sum_setIntegral_abs_kernel_sub_le hd hω.toIsMonotoneKernel hΩ_meas hΩ_bdd hκ o i hx)
    u u_vec).trans_eq ?_
  rw [discrRhsAlpha_def, discrRhsAlphaConst_def, discrWeightErr_def]
  dsimp [discrRhsGeomConst]; ring

/-- History-shifted unweighted semi-discrete operator error bound for all $t \in [0, T]$. -/
theorem norm_contOperator_historyShift_sub_embed_le (u : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u_vec : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    ‖contOperator th hω.toIsAdmissibleKernel hT Ω (historyShift u t) -
        embedOp hΩ_meas hΩ_bdd hκ o (discrOperator hT.le th ω hΩ_bdd hκ o
          (LinftyPtw.ofContinuousMapCLM (historyShift u_vec t)))‖ ≤
      discrRhsBeta d th ω * sSup ((fun s : Set.Icc (0 : ℝ) T ↦
        ‖u s - embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)‖) '' {s | s.1 ≤ t.1}) +
        discrRhsAlpha d th ω κ :=
  (norm_contOperator_sub_embed_discrOperator_le hd th hω hT hΩ_meas hΩ_bdd hκ o (historyShift u t)
    (historyShift u_vec t)).trans (add_le_add (mul_le_mul_of_nonneg_left
    (norm_historyShift_embed_sub_le hΩ_meas hΩ_bdd hκ o u u_vec t)
    (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)) le_rfl)

section WeightedProp313
variable {ωBar : ℝ → ℝ} (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r)
  (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0))
  (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r) (hκ_lt : κ < δ / Real.sqrt d)
  (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (hw : IsPartialAreaWeights δ κ o w)
include hωBar_nn hωBar_anti hωBar_eq hκ_lt hw

/-- Partial-area-weighted discretization error bound on memory trajectories in
$C^0([-T, 0], \cdot)$ for $d \ge 2$ and $0 < \kappa < \delta / \sqrt{d}$. -/
theorem norm_contOperator_sub_embed_discrWeightedOperator_le
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    ‖contOperator th hω.toIsAdmissibleKernel hT Ω u -
        embedOp hΩ_meas hΩ_bdd hκ o (discrWeightedOperator hT.le th w ωBar hΩ_bdd hκ o
          (LinftyPtw.ofContinuousMapCLM u_vec))‖ ≤
      discrRhsBeta d th ω * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
        weightedDiscrRhsAlpha d th δ ω κ := by
  have hop : discrWeightedOperator hT.le th w ωBar hΩ_bdd hκ o
        (LinftyPtw.ofContinuousMapCLM u_vec) =
      discrGenOp hT.le th hκ o (fun i j ↦ w i j * ωBar ‖gridCenter κ o j - gridCenter κ o i‖)
        u_vec := funext fun _ ↦ funext fun _ ↦ by
    simp [discrWeightedOperator_apply, discrWeightedBondForce_def,
      LinftyPtw.ofContinuousMapCLM_apply, discrGenOp]
  rw [hop]; refine (norm_contOperator_sub_embed_discrGen_le hd th hω hT hΩ_meas hΩ_bdd hκ o
    (fun i j ↦ w i j * ωBar ‖gridCenter κ o j - gridCenter κ o i‖)
    (weightedDiscrWeightErr_nonneg d hω hκ.le) (fun i _ hx ↦
      sum_setIntegral_abs_weightedKernel_sub_le hd hω hωBar_nn hωBar_anti hωBar_eq hΩ_meas
        hΩ_bdd hκ hκ_lt o w hw i hx) u u_vec).trans_eq ?_
  rw [weightedDiscrRhsAlpha_def, weightedDiscrRhsAlphaConst_def, weightedDiscrWeightErr_def]
  dsimp [discrRhsGeomConst]; ring

/-- History-shifted partial-area-weighted semi-discrete operator error bound for $d \ge 2$ and
$0 < \kappa < \delta / \sqrt{d}$. -/
theorem norm_contOperator_historyShift_sub_embed_weighted_le
    (u : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u_vec : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    ‖contOperator th hω.toIsAdmissibleKernel hT Ω (historyShift u t) -
        embedOp hΩ_meas hΩ_bdd hκ o (discrWeightedOperator hT.le th w ωBar hΩ_bdd hκ o
          (LinftyPtw.ofContinuousMapCLM (historyShift u_vec t)))‖ ≤
      discrRhsBeta d th ω * sSup ((fun s : Set.Icc (0 : ℝ) T ↦
        ‖u s - embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)‖) '' {s | s.1 ≤ t.1}) +
        weightedDiscrRhsAlpha d th δ ω κ :=
  (norm_contOperator_sub_embed_discrWeightedOperator_le hd th hω hT hΩ_meas hΩ_bdd hκ o hωBar_nn
    hωBar_anti hωBar_eq hκ_lt w hw (historyShift u t) (historyShift u_vec t)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (norm_historyShift_embed_sub_le hΩ_meas hΩ_bdd hκ o u u_vec t)
      (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)) le_rfl)
end WeightedProp313

end Prop313

end RhsError

/-! ### 2. Transport Lemma -/

section Transport

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))

section TransportOps
variable (T : ℝ)
/-- Isometric $C^1$-trajectory transport operator $\mathcal{K}_\kappa$. -/
noncomputable def embedOpC1 :
    C1Space T (DiscrSpace hΩ_bdd hκ o) →L[ℝ] C1Space T (SpatialLp d Ω) :=
  ContinuousLinearMap.mapC1 (embedOp hΩ_meas hΩ_bdd hκ o) T
/-- Explicit unfolding formula for `embedOpC1`. -/
theorem embedOpC1_def : embedOpC1 hΩ_meas hΩ_bdd hκ o T =
    ContinuousLinearMap.mapC1 (embedOp hΩ_meas hΩ_bdd hκ o) T := by rfl
/-- Pointwise evaluation of `embedOpC1`. -/
@[simp] theorem embedOpC1_apply (u : C1Space T (DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    embedOpC1 hΩ_meas hΩ_bdd hκ o T u t = embedOp hΩ_meas hΩ_bdd hκ o (u t) :=
  ContinuousLinearMap.mapC1_apply (embedOp hΩ_meas hΩ_bdd hκ o) T u t
/-- Time-derivative transport identity. -/
@[simp] theorem embedOpC1_derivMap (u : C1Space T (DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) : (embedOpC1 hΩ_meas hΩ_bdd hκ o T u).derivMap t =
      embedOp hΩ_meas hΩ_bdd hκ o (u.derivMap t) :=
  ContinuousLinearMap.mapC1_derivMap (embedOp hΩ_meas hΩ_bdd hκ o) T u t
/-- The $C^1$ embedding `embedOpC1` is an exact linear isometry. -/
@[simp] theorem norm_embedOpC1 (u : C1Space T (DiscrSpace hΩ_bdd hκ o)) :
    ‖embedOpC1 hΩ_meas hΩ_bdd hκ o T u‖ = ‖u‖ := by
  rw [C1Space.norm_def, C1Space.norm_def,
    ← norm_embedOpC0 hΩ_meas hΩ_bdd hκ o T u.toContinuousMap,
    ← norm_embedOpC0 hΩ_meas hΩ_bdd hκ o T u.derivMap]
  congr 2 <;> refine ContinuousMap.ext fun t ↦ ?_ <;> simp

/-- Product $C^1$-trajectory transport operator $\mathcal{K}_\kappa^2$. -/
noncomputable def embedOpProdC1 :
    C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o) →L[ℝ]
      C1Space T (SpatialLp d Ω × SpatialLp d Ω) :=
  ContinuousLinearMap.mapC1 (embedOpProd hΩ_meas hΩ_bdd hκ o) T
/-- Explicit unfolding formula for `embedOpProdC1`. -/
theorem embedOpProdC1_def : embedOpProdC1 hΩ_meas hΩ_bdd hκ o T =
    ContinuousLinearMap.mapC1 (embedOpProd hΩ_meas hΩ_bdd hκ o) T := by rfl
/-- Pointwise evaluation of `embedOpProdC1`. -/
@[simp] theorem embedOpProdC1_apply
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U t =
      (embedOp hΩ_meas hΩ_bdd hκ o (U t).1, embedOp hΩ_meas hΩ_bdd hκ o (U t).2) := by
  rw [embedOpProdC1_def, ContinuousLinearMap.mapC1_apply, embedOpProd_apply]
/-- Time-derivative evaluation of `embedOpProdC1`. -/
@[simp] theorem embedOpProdC1_derivMap
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U).derivMap t =
      (embedOp hΩ_meas hΩ_bdd hκ o (U.derivMap t).1,
        embedOp hΩ_meas hΩ_bdd hκ o (U.derivMap t).2) := by
  rw [embedOpProdC1_def, ContinuousLinearMap.mapC1_derivMap, embedOpProd_apply]
end TransportOps

/-- Integral transport identity for `embedOpC1`. -/
theorem embedOpC1_ftc {T : ℝ} (hT : 0 < T) (u : C1Space T (DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) :
    embedOpC1 hΩ_meas hΩ_bdd hκ o T u t -
        embedOpC1 hΩ_meas hΩ_bdd hκ o T u ⟨0, le_rfl, hT.le⟩ =
      ∫ s in (0 : ℝ)..t.1, Function.extend Subtype.val
        (fun τ : Set.Icc (0 : ℝ) T ↦ embedOp hΩ_meas hΩ_bdd hκ o (u.derivMap τ)) 0 s :=
  ContinuousLinearMap.mapC1_ftc hT (embedOp hΩ_meas hΩ_bdd hκ o) u t

private theorem embedOpProd_eq_prodMap : embedOpProd hΩ_meas hΩ_bdd hκ o =
    (embedOp hΩ_meas hΩ_bdd hκ o).prodMap (embedOp hΩ_meas hΩ_bdd hκ o) :=
  ContinuousLinearMap.ext fun uv ↦ embedOpProd_apply hΩ_meas hΩ_bdd hκ o uv

/-- Equivalence between discrete reduced memory-ODE solutions and transported reduced
memory-ODE solutions under $\mathcal{K}_\kappa^2$ and $\mathcal{P}_\kappa^2$. -/
theorem isReducedMemorySol_embedOpProdC1_iff {T : ℝ} (hT : 0 ≤ T) {ρ : ℝ}
    (F_disc : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o) → DiscrSpace hΩ_bdd hκ o)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o)
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) :
    IsReducedMemorySol hT ρ
        (fun w : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω) ↦ embedOp hΩ_meas hΩ_bdd hκ o
          (F_disc ((⟨projOp hΩ_meas hΩ_bdd hκ o, (projOp hΩ_meas hΩ_bdd hκ o).continuous⟩ :
            C(SpatialLp d Ω, DiscrSpace hΩ_bdd hκ o)).comp w)))
        (embedOpC0 hΩ_meas hΩ_bdd hκ o T b_d) (embedOp hΩ_meas hΩ_bdd hκ o u₀_d)
        (embedOp hΩ_meas hΩ_bdd hκ o v₀_d) (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U) ↔
      IsReducedMemorySol hT ρ F_disc b_d u₀_d v₀_d U := by
  have hinj : Function.Injective (embedOp hΩ_meas hΩ_bdd hκ o) := fun a b h ↦ by
    simpa [projOp_embedOp_apply] using congrArg (projOp hΩ_meas hΩ_bdd hκ o) h
  have hcomp : (⟨projOp hΩ_meas hΩ_bdd hκ o, (projOp hΩ_meas hΩ_bdd hκ o).continuous⟩ :
      C(SpatialLp d Ω, DiscrSpace hΩ_bdd hκ o)).comp
        (ContinuousMap.fst.comp (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U).toContinuousMap) =
      ContinuousMap.fst.comp U.toContinuousMap := ContinuousMap.ext fun t ↦ by
    change projOp hΩ_meas hΩ_bdd hκ o (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U t).1 = (U t).1
    rw [embedOpProdC1_apply, projOp_embedOp_apply]
  rw [isReducedMemorySol_def, isReducedMemorySol_def]
  refine ⟨fun ⟨hode, h0⟩ ↦ ⟨fun t ↦ ?_, ?_⟩, fun ⟨hode, h0⟩ ↦ ⟨fun t ↦ ?_, ?_⟩⟩
  · have ht := hode t; rw [embedOpProdC1_derivMap, embedOpProdC1_apply,
      ContinuousLinearMap.comp_historyShift, hcomp, embedOpC0_apply] at ht
    exact Prod.ext (hinj (congrArg Prod.fst ht))
      (hinj ((congrArg Prod.snd ht).trans (by rw [← map_add, ← map_smul])))
  · rw [embedOpProdC1_apply] at h0
    exact Prod.ext (hinj (congrArg Prod.fst h0)) (hinj (congrArg Prod.snd h0))
  · rw [embedOpProdC1_derivMap, embedOpProdC1_apply, ContinuousLinearMap.comp_historyShift,
      hcomp, embedOpC0_apply, hode t]; dsimp only; rw [map_smul, map_add]
  · rw [embedOpProdC1_apply, h0]

end Transport

/-! ### 3. Reusable Semi-Discrete Grönwall Convergence Engine -/

section ConvergenceEngine

section PointwiseEngine
variable {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) {E E_d : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E_d] [NormedSpace ℝ E_d]
  (K : E_d →L[ℝ] E) {F_cont : C(Set.Icc (-T) (0 : ℝ), E) → E}
  {F_disc : C(Set.Icc (-T) (0 : ℝ), E_d) → E_d} {b : C(Set.Icc (0 : ℝ) T, E)}
  {b_d : C(Set.Icc (0 : ℝ) T, E_d)} {u₀ v₀ : E} {u₀_d v₀_d : E_d}
include hρ

/-- Quantitative Volterra-Grönwall convergence bound for reduced $C^1([0, T], E \times E)$
solutions under an abstract bounded linear embedding $K : E_d \to_{\mathcal{L}} E$. -/
theorem norm_reduced_sub_embed_le_of_discrRhsErr {U : C1Space T (E × E)}
    {U_d : C1Space T (E_d × E_d)} (hU : IsReducedMemorySol hT.le ρ F_cont b u₀ v₀ U)
    (hU_d : IsReducedMemorySol hT.le ρ F_disc b_d u₀_d v₀_d U_d) {β α : ℝ} (hβ : 0 ≤ β)
    (hα : 0 ≤ α)
    (herr : ∀ t : Set.Icc (0 : ℝ) T,
      ‖F_cont (historyShift (ContinuousMap.fst.comp U.toContinuousMap) t) -
          K (F_disc (historyShift (ContinuousMap.fst.comp U_d.toContinuousMap) t))‖ ≤
        β * sSup ((fun s : Set.Icc (0 : ℝ) T ↦ ‖(U s).1 - K (U_d s).1‖) '' {s | s.1 ≤ t.1}) + α)
    (t : Set.Icc (0 : ℝ) T) :
    ‖U t - (K.prodMap K) (U_d t)‖ ≤ (max ‖u₀ - K u₀_d‖ ‖v₀ - K v₀_d‖ +
      (T / ρ) * ‖b - (⟨K, K.continuous⟩ : C(E_d, E)).comp b_d‖ + (t.1 / ρ) * α) *
        Real.exp (t.1 * max 1 (β / ρ)) := by
  let W : C1Space T (E × E) := U - ContinuousLinearMap.mapC1 (K.prodMap K) T U_d
  let b_err := b - (⟨K, K.continuous⟩ : C(E_d, E)).comp b_d
  let B := max 1 (β / ρ); have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  let α₀ := max ‖u₀ - K u₀_d‖ ‖v₀ - K v₀_d‖ + (T / ρ) * ‖b_err‖
  have hα₀ : 0 ≤ α₀ := add_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (by positivity)
  let Δ : ℝ → ℝ := fun s ↦ ‖historyShift W.toContinuousMap (clampIcc hT.le s)‖
  have hΔ_cont : Continuous Δ :=
    ((continuous_historyShift W.toContinuousMap).comp (continuous_clampIcc hT.le)).norm
  have hW_pt : ∀ s : Set.Icc (0 : ℝ) T, W s = ((U s).1 - K (U_d s).1, (U s).2 - K (U_d s).2) :=
    fun s ↦ by dsimp [W]; rw [C1Space.sub_apply, ContinuousLinearMap.mapC1_apply]; rfl
  have hW0 : ‖W ⟨0, le_rfl, hT.le⟩‖ = max ‖u₀ - K u₀_d‖ ‖v₀ - K v₀_d‖ := by
    rw [show W ⟨0, le_rfl, hT.le⟩ = (u₀ - K u₀_d, v₀ - K v₀_d) by rw [hW_pt, hU.2, hU_d.2],
      Prod.norm_def]
  have hineq : ∀ r ∈ Set.Icc 0 T, Δ r ≤ (α₀ + (r / ρ) * α) + ∫ s in (0 : ℝ)..r, B * Δ s := by
    intro r hr; let r' : Set.Icc (0 : ℝ) T := ⟨r, hr⟩
    rw [show Δ r = ‖historyShift W.toContinuousMap r'‖ by simp [Δ, r', clampIcc_of_mem hT.le hr]]
    refine norm_historyShift_le_of_prefix W.toContinuousMap r' (add_nonneg (add_nonneg hα₀
      (mul_nonneg (div_nonneg hr.1 hρ.le) hα)) (intervalIntegral.integral_nonneg hr.1
      fun _ _ ↦ mul_nonneg hB (norm_nonneg _))) fun τ hτ ↦ ?_
    have hderiv_bd : ∀ s ∈ Set.Ioc (0 : ℝ) τ.1, ‖Function.extend Subtype.val W.derivMap 0 s‖ ≤
        B * Δ s + (ρ⁻¹ * ‖b_err‖ + ρ⁻¹ * α) := fun s hs ↦ by
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, (hs.2.trans hτ).trans hr.2⟩
      let s' : Set.Icc (0 : ℝ) T := ⟨s, hsT⟩
      have hΔs : Δ s = ‖historyShift W.toContinuousMap s'‖ := by
        simp [Δ, s', clampIcc_of_mem hT.le hsT]
      have hsup : sSup ((fun τ₀ : Set.Icc (0 : ℝ) T ↦ ‖(U τ₀).1 - K (U_d τ₀).1‖) ''
          {τ₀ | τ₀.1 ≤ s'.1}) ≤ Δ s :=
        csSup_le ⟨_, ⟨s', (le_rfl : s'.1 ≤ s'.1), rfl⟩⟩ fun _ ⟨τ₀, hτ₀, h⟩ ↦ h ▸
          (by rw [hW_pt]; exact le_max_left _ _ : ‖(U τ₀).1 - K (U_d τ₀).1‖ ≤ ‖W τ₀‖).trans
            ((norm_le_norm_historyShift_of_le W.toContinuousMap hτ₀).trans_eq hΔs.symm)
      rw [extend_Icc_of_mem W.derivMap hsT, show W.derivMap s' = ((U s').2 - K (U_d s').2,
          ρ⁻¹ • ((b s' - K (b_d s')) + (F_cont (historyShift (ContinuousMap.fst.comp
            U.toContinuousMap) s') - K (F_disc (historyShift (ContinuousMap.fst.comp
              U_d.toContinuousMap) s'))))) by
          dsimp [W]; rw [C1Space.derivMap_sub, ContinuousMap.sub_apply,
            ContinuousLinearMap.mapC1_derivMap, hU.1 s', hU_d.1 s']
          change (_, _) - (K _, K _) = _; ext <;>
            simp [map_smul, map_add, smul_add, sub_eq_add_neg]; abel, Prod.norm_def]
      refine max_le (((((by rw [hW_pt]; exact le_max_right _ _ : ‖(U s').2 - K (U_d s').2‖ ≤
          ‖W s'‖).trans ((norm_le_norm_historyShift_of_le W.toContinuousMap le_rfl).trans_eq
          hΔs.symm)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))).trans
        (le_add_of_nonneg_right (by positivity))) ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      exact ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        (ContinuousMap.norm_coe_le_norm b_err s') ((herr s').trans (add_le_add
          (mul_le_mul_of_nonneg_left hsup hβ) le_rfl)))) (inv_nonneg.mpr hρ.le)).trans_eq
        (by ring)).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (norm_nonneg _)) le_rfl)
    have hintΔ : ∀ u, IntervalIntegrable (fun s ↦ B * Δ s) volume 0 u := fun u ↦
      (continuous_const.mul hΔ_cont).intervalIntegrable 0 u
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le τ.2.1
      (Eventually.of_forall hderiv_bd) ((hintΔ τ.1).add intervalIntegrable_const)
    rw [intervalIntegral.integral_add (f := fun s ↦ B * Δ s) (hintΔ τ.1) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm_int
    have hmono_int := intervalIntegral.integral_mono_interval le_rfl τ.2.1 hτ
      (Eventually.of_forall fun _ ↦ mul_nonneg hB (norm_nonneg _)) (hintΔ r)
    have hmul : ∀ {c t₂ : ℝ}, 0 ≤ c → τ.1 ≤ t₂ → τ.1 * (ρ⁻¹ * c) ≤ (t₂ / ρ) * c :=
      fun hc ht ↦ by rw [← mul_assoc, ← div_eq_mul_inv]; gcongr
    rw [eq_add_of_sub_eq' (C1Space.ftc hT W τ)]; refine (norm_add_le _ _).trans ?_
    dsimp [α₀]; linarith [hmul (norm_nonneg b_err) τ.2.2, hmul hα hτ]
  have hWt : ‖U t - (K.prodMap K) (U_d t)‖ ≤ Δ t.1 := by
    rw [show U t - (K.prodMap K) (U_d t) = W t by
      dsimp [W]; rw [C1Space.sub_apply, ContinuousLinearMap.mapC1_apply]; rfl]
    simpa [Δ, clampIcc_of_mem hT.le t.2] using
      norm_le_norm_historyShift_of_le W.toContinuousMap (t := t) le_rfl
  exact hWt.trans (volterra_gronwall_exp hT.le hB hΔ_cont.continuousOn (fun r₁ _ r₂ _ hr ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr hρ.le) hα))
    hineq t.1 t.2)

/-- Uniform $C^0([0, T], E \times E)$ Grönwall convergence bound for order-reduced solutions. -/
theorem norm_reduced_c0_sub_embed_le_of_discrRhsErr {U : C1Space T (E × E)}
    {U_d : C1Space T (E_d × E_d)} (hU : IsReducedMemorySol hT.le ρ F_cont b u₀ v₀ U)
    (hU_d : IsReducedMemorySol hT.le ρ F_disc b_d u₀_d v₀_d U_d) {β α : ℝ} (hβ : 0 ≤ β)
    (hα : 0 ≤ α)
    (herr : ∀ t : Set.Icc (0 : ℝ) T,
      ‖F_cont (historyShift (ContinuousMap.fst.comp U.toContinuousMap) t) -
          K (F_disc (historyShift (ContinuousMap.fst.comp U_d.toContinuousMap) t))‖ ≤
        β * sSup ((fun s : Set.Icc (0 : ℝ) T ↦ ‖(U s).1 - K (U_d s).1‖) '' {s | s.1 ≤ t.1}) + α) :
    ‖U.toContinuousMap - (ContinuousLinearMap.mapC1 (K.prodMap K) T U_d).toContinuousMap‖ ≤
      (max ‖u₀ - K u₀_d‖ ‖v₀ - K v₀_d‖ +
          (T / ρ) * ‖b - (⟨K, K.continuous⟩ : C(E_d, E)).comp b_d‖ + (T / ρ) * α) *
        Real.exp (T * max 1 (β / ρ)) := by
  have hnn : 0 ≤ max ‖u₀ - K u₀_d‖ ‖v₀ - K v₀_d‖ +
      (T / ρ) * ‖b - (⟨K, K.continuous⟩ : C(E_d, E)).comp b_d‖ + (T / ρ) * α :=
    add_nonneg (add_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (by positivity))
      (by positivity)
  rw [ContinuousMap.norm_le _ (mul_nonneg hnn (Real.exp_pos _).le)]; intro t
  rw [ContinuousMap.sub_apply, ContinuousLinearMap.mapC1_apply]
  exact (norm_reduced_sub_embed_le_of_discrRhsErr hT hρ K hU hU_d hβ hα herr t).trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right t.2.2 hρ.le) hα))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right t.2.2
      (le_trans zero_le_one (le_max_left _ _))))
    (Real.exp_pos _).le hnn)

/-- Quantitative $C^1([0, T], E)$ convergence estimate for second-order memory-ODE solutions via
order reduction and the Volterra-Grönwall bound. -/
theorem norm_c1_sub_embed_le_of_discrRhsErr {u : C2Space T E} {u_d : C2Space T E_d}
    (hu : IsSecondOrderMemorySol hT.le ρ F_cont b u₀ v₀ u)
    (hu_d : IsSecondOrderMemorySol hT.le ρ F_disc b_d u₀_d v₀_d u_d) {β α : ℝ} (hβ : 0 ≤ β)
    (hα : 0 ≤ α)
    (herr : ∀ t : Set.Icc (0 : ℝ) T, ‖F_cont (historyShift u.toContinuousMap t) -
        K (F_disc (historyShift u_d.toContinuousMap t))‖ ≤ β * sSup ((fun s ↦
        ‖u s - K (u_d s)‖) '' {s : Set.Icc (0 : ℝ) T | s.1 ≤ t.1}) + α) :
    ‖u.toC1Space - ContinuousLinearMap.mapC1 K T u_d.toC1Space‖ ≤
      (max ‖u₀ - K u₀_d‖ ‖v₀ - K v₀_d‖ +
          (T / ρ) * ‖b - (⟨K, K.continuous⟩ : C(E_d, E)).comp b_d‖ + (T / ρ) * α) *
        Real.exp (T * max 1 (β / ρ)) := by
  have hred_eq :
      (u.toC1Space - ContinuousLinearMap.mapC1 K T u_d.toC1Space).toContinuousMap.prodMk
          (u.toC1Space - ContinuousLinearMap.mapC1 K T u_d.toC1Space).derivMap =
        u.toReduced.toContinuousMap -
          (ContinuousLinearMap.mapC1 (K.prodMap K) T u_d.toReduced).toContinuousMap :=
    ContinuousMap.ext fun t ↦ Prod.ext
      (by change u t - ContinuousLinearMap.mapC1 K T u_d.toC1Space t = _; simp)
      (by change u.derivMap t - (ContinuousLinearMap.mapC1 K T u_d.toC1Space).derivMap t = _; simp)
  rw [norm_c1_eq_norm_reduced_c0, hred_eq]
  refine norm_reduced_c0_sub_embed_le_of_discrRhsErr hT hρ K
    ((isReducedMemorySol_toReduced_iff hT.le hρ F_cont b u₀ v₀ u).mpr hu)
    ((isReducedMemorySol_toReduced_iff hT.le hρ F_disc b_d u₀_d v₀_d u_d).mpr hu_d) hβ hα
    fun t ↦ ?_
  rw [show ContinuousMap.fst.comp u.toReduced.toContinuousMap = u.toContinuousMap from
      ContinuousMap.ext fun s ↦ congrArg Prod.fst (C2Space.toReduced_apply u s),
    show ContinuousMap.fst.comp u_d.toReduced.toContinuousMap = u_d.toContinuousMap from
      ContinuousMap.ext fun s ↦ congrArg Prod.fst (C2Space.toReduced_apply u_d s)]
  simpa only [C2Space.toReduced_apply] using herr t

end PointwiseEngine

private theorem tendsto_gronwall_bound {T ρ β : ℝ} {e₁ e₂ eb α : ℕ → ℝ}
    (he₁ : Tendsto e₁ atTop (nhds 0)) (he₂ : Tendsto e₂ atTop (nhds 0))
    (heb : Tendsto eb atTop (nhds 0)) (hα : Tendsto α atTop (nhds 0)) :
    Tendsto (fun n ↦ (max (e₁ n) (e₂ n) + (T / ρ) * eb n + (T / ρ) * α n) *
      Real.exp (T * max 1 (β / ρ))) atTop (nhds 0) :=
  (show ((max (0 : ℝ) 0 + (T / ρ) * 0 + (T / ρ) * 0) * Real.exp (T * max 1 (β / ρ))) = 0 by
    simp) ▸ (((he₁.max he₂).add (tendsto_const_nhds.mul heb)).add
    (tendsto_const_nhds.mul hα)).mul_const _

private theorem isBigO_gronwall_bound {T ρ β : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ)
    {e₁ e₂ eb α κ_seq : ℕ → ℝ} (he₁_nn : ∀ n, 0 ≤ e₁ n) (he₂_nn : ∀ n, 0 ≤ e₂ n)
    (heb_nn : ∀ n, 0 ≤ eb n) (hα_nn : ∀ n, 0 ≤ α n) (he₁ : e₁ =O[atTop] κ_seq)
    (he₂ : e₂ =O[atTop] κ_seq) (heb : eb =O[atTop] κ_seq) (hα : α =O[atTop] κ_seq) :
    (fun n ↦ (max (e₁ n) (e₂ n) + (T / ρ) * eb n + (T / ρ) * α n) *
      Real.exp (T * max 1 (β / ρ))) =O[atTop] κ_seq := by
  refine (Asymptotics.isBigO_of_le atTop fun n ↦ ?_).trans ((((he₁.add he₂).add
    (heb.const_mul_left (T / ρ))).add (hα.const_mul_left (T / ρ))).const_mul_left
      (Real.exp (T * max 1 (β / ρ))))
  have := he₁_nn n; have := he₂_nn n; have := heb_nn n; have := hα_nn n
  rw [Real.norm_of_nonneg (by positivity)]
  exact ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (max_le
    (le_add_of_nonneg_right (he₂_nn n)) (le_add_of_nonneg_left (he₁_nn n))) le_rfl) le_rfl)
    (Real.exp_pos _).le)).trans (le_abs_self _)

section SeqConvergence
variable {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {E_d : ℕ → Type*} [∀ n, NormedAddCommGroup (E_d n)]
  [∀ n, NormedSpace ℝ (E_d n)] (K : ∀ n, E_d n →L[ℝ] E)
  {F_cont : C(Set.Icc (-T) (0 : ℝ), E) → E} {b : C(Set.Icc (0 : ℝ) T, E)}
  {F_disc : ∀ n, C(Set.Icc (-T) (0 : ℝ), E_d n) → E_d n}
  {b_d : ∀ n, C(Set.Icc (0 : ℝ) T, E_d n)} {u₀ v₀ : E} {u₀_d v₀_d : ∀ n, E_d n}
  {u : C2Space T E} {u_d : ∀ n, C2Space T (E_d n)}
  (hu : IsSecondOrderMemorySol hT.le ρ F_cont b u₀ v₀ u)
  (hu_d : ∀ n, IsSecondOrderMemorySol hT.le ρ (F_disc n) (b_d n) (u₀_d n) (v₀_d n) (u_d n))
  {β : ℝ} (hβ : 0 ≤ β) {α : ℕ → ℝ} (hα_nn : ∀ n, 0 ≤ α n)
  (herr : ∀ (n : ℕ) (t : Set.Icc (0 : ℝ) T), ‖F_cont (historyShift u.toContinuousMap t) -
      K n (F_disc n (historyShift (u_d n).toContinuousMap t))‖ ≤ β * sSup ((fun s ↦
      ‖u s - K n (u_d n s)‖) '' {s : Set.Icc (0 : ℝ) T | s.1 ≤ t.1}) + α n)
include hρ hu hu_d hβ hα_nn herr

/-- General $C^1([0, T], E)$ convergence criterion for sequences of semi-discrete second-order
memory-ODE solutions under an abstract sequence of bounded linear embeddings $K_n$. -/
theorem tendsto_c1_sub_embed_of_discrRhsErr
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ - K n (u₀_d n)‖) atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ - K n (v₀_d n)‖) atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b - (⟨K n, (K n).continuous⟩ : C(E_d n, E)).comp (b_d n)‖)
      atTop (nhds 0)) (hα_tend : Tendsto α atTop (nhds 0)) :
    Tendsto (fun n ↦ ‖u.toC1Space - ContinuousLinearMap.mapC1 (K n) T (u_d n).toC1Space‖)
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_gronwall_bound hu₀_tend hv₀_tend hb_tend hα_tend) (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_c1_sub_embed_le_of_discrRhsErr hT hρ (K n) hu (hu_d n) hβ (hα_nn n) (herr n))

/-- General linear $O(\kappa_n)$ convergence rate in $C^1([0, T], E)$ for sequences of
semi-discrete second-order memory-ODE solutions. -/
theorem isBigO_c1_sub_embed_of_discrRhsErr
    {κ_seq : ℕ → ℝ} (hu₀_O : (fun n ↦ ‖u₀ - K n (u₀_d n)‖) =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ - K n (v₀_d n)‖) =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b - (⟨K n, (K n).continuous⟩ : C(E_d n, E)).comp (b_d n)‖)
      =O[atTop] κ_seq) (hα_O : α =O[atTop] κ_seq) :
    (fun n ↦ ‖u.toC1Space - ContinuousLinearMap.mapC1 (K n) T (u_d n).toC1Space‖)
      =O[atTop] κ_seq :=
  (Asymptotics.isBigO_of_le atTop fun n ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_c1_sub_embed_le_of_discrRhsErr hT hρ
      (K n) hu (hu_d n) hβ (hα_nn n) (herr n)).trans (le_abs_self _)).trans
    (isBigO_gronwall_bound hT.le hρ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _) hα_nn hu₀_O hv₀_O hb_O hα_O)

end SeqConvergence

end ConvergenceEngine

/-! ### 4. Convergence of the Semi-Discrete Solutions -/

section ConvergenceTheorems

private theorem embedOpC0_eq_comp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (T : ℝ) (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) :
    embedOpC0 hΩ_meas hΩ_bdd hκ o T b_d = (⟨embedOp hΩ_meas hΩ_bdd hκ o,
      (embedOp hΩ_meas hΩ_bdd hκ o).continuous⟩ : C(DiscrSpace hΩ_bdd hκ o, SpatialLp d Ω)).comp
        b_d := ContinuousMap.ext fun t ↦ embedOpC0_apply hΩ_meas hΩ_bdd hκ o T b_d t

private theorem tendsto_mul_seq_zero {c : ℝ} {κ_seq : ℕ → ℝ}
    (hκ : Tendsto κ_seq atTop (nhds 0)) : Tendsto (fun n ↦ c * κ_seq n) atTop (nhds 0) :=
  mul_zero c ▸ tendsto_const_nhds.mul hκ

section MainTheorems

variable {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω)
  {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (th : StretchThresholds)
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n)
  (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
  (u₀ v₀ : SpatialLp d Ω) (b_d : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (u₀_d v₀_d : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n))
include hd hρ

section UnweightedC1
variable (u : C2Space T (SpatialLp d Ω))
  (hu : IsSecondOrderMemorySol hT.le ρ (contOperator th hω.toIsAdmissibleKernel hT Ω) b u₀ v₀ u)
  (u_d : ∀ n, C2Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (hu_d : ∀ n, IsSecondOrderMemorySol hT.le ρ (discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq n)
    (o_seq n)) (b_d n) (u₀_d n) (v₀_d n) (u_d n))
include hu hu_d

/-- Convergence of the semi-discrete second-order solutions in $C^1([0, T], L^\infty(\Omega)^d)$
as $\kappa_n \to 0^+$. -/
theorem tendsto_semiDiscreteSol_c1 (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n ↦
        ‖u.toC1Space - embedOpC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      atTop (nhds 0) := by
  simp_rw [embedOpC1_def]; exact tendsto_c1_sub_embed_of_discrRhsErr hT hρ
    (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hu hu_d
    (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
    (fun n ↦ discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le) (fun n t ↦ by
      rw [discrOperatorC0_def]; exact norm_contOperator_historyShift_sub_embed_le hd th hω hT
        hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) _ _ t) hu₀_tend hv₀_tend
    (by simpa only [← embedOpC0_eq_comp] using hb_tend)
    (by simpa only [discrRhsAlpha_def] using tendsto_mul_seq_zero hκ_tend)

/-- Linear $O(\kappa_n)$ convergence rate of the semi-discrete second-order solutions in
$C^1([0, T], L^\infty(\Omega)^d)$. -/
theorem isBigO_semiDiscreteSol_c1
    (hu₀_O : (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      =O[atTop] κ_seq) :
    (fun n ↦
        ‖u.toC1Space - embedOpC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      =O[atTop] κ_seq := by
  simp_rw [embedOpC1_def]; exact isBigO_c1_sub_embed_of_discrRhsErr hT hρ
    (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hu hu_d
    (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
    (fun n ↦ discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le) (fun n t ↦ by
      rw [discrOperatorC0_def]; exact norm_contOperator_historyShift_sub_embed_le hd th hω hT
        hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) _ _ t) hu₀_O hv₀_O
    (by simpa only [← embedOpC0_eq_comp] using hb_O)
    ((isBigO_refl κ_seq atTop).const_mul_left (discrRhsAlphaConst d th ω))

end UnweightedC1

section UnweightedReducedC0
variable (U : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
  (hU : IsReducedMemorySol hT.le ρ (contOperator th hω.toIsAdmissibleKernel hT Ω) b u₀ v₀ U)
  (U_d : ∀ n, C1Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n) ×
    DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (hU_d : ∀ n, IsReducedMemorySol hT.le ρ (discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq n)
    (o_seq n)) (b_d n) (u₀_d n) (v₀_d n) (U_d n))
include hU hU_d

private theorem norm_reduced_c0_unweighted_le (n : ℕ) :
    ‖U.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T
        (U_d n)).toContinuousMap‖ ≤
      (max ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖
          ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖ +
        (T / ρ) * ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖ +
        (T / ρ) * discrRhsAlpha d th ω (κ_seq n)) *
      Real.exp (T * max 1 (discrRhsBeta d th ω / ρ)) := by
  rw [embedOpProdC1_def, embedOpProd_eq_prodMap, embedOpC0_eq_comp]
  exact norm_reduced_c0_sub_embed_le_of_discrRhsErr hT hρ
    (embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hU (hU_d n)
    (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
    (discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le) fun t ↦ by
      rw [discrOperatorC0_def]; exact norm_contOperator_historyShift_sub_embed_le hd th hω hT
        hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) _ _ t

/-- Convergence of the semi-discrete order-reduced solutions in
$C^0([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$ as $\kappa_n \to 0^+$. -/
theorem tendsto_semiDiscreteReducedSol_c0 (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n ↦ ‖U.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (U_d n)).toContinuousMap‖)
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_gronwall_bound (β := discrRhsBeta d th ω) hu₀_tend hv₀_tend hb_tend
      (by simpa only [discrRhsAlpha_def] using tendsto_mul_seq_zero hκ_tend))
    (fun _ ↦ norm_nonneg _) (norm_reduced_c0_unweighted_le hd hω hT hρ th hΩ_meas hΩ_bdd
      hκ_seq o_seq b u₀ v₀ b_d u₀_d v₀_d U hU U_d hU_d)

/-- Linear $O(\kappa_n)$ convergence rate of the semi-discrete order-reduced solutions in
$C^0([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$. -/
theorem isBigO_semiDiscreteReducedSol_c0
    (hu₀_O : (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      =O[atTop] κ_seq) :
    (fun n ↦ ‖U.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (U_d n)).toContinuousMap‖)
      =O[atTop] κ_seq :=
  (Asymptotics.isBigO_of_le atTop fun n ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_reduced_c0_unweighted_le hd hω hT hρ th
      hΩ_meas hΩ_bdd hκ_seq o_seq b u₀ v₀ b_d u₀_d v₀_d U hU U_d hU_d n).trans
      (le_abs_self _)).trans (isBigO_gronwall_bound (β := discrRhsBeta d th ω) hT.le hρ
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun n ↦ discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le) hu₀_O hv₀_O hb_O
    ((isBigO_refl κ_seq atTop).const_mul_left (discrRhsAlphaConst d th ω)))

end UnweightedReducedC0

section WeightedC1
variable {ωBar : ℝ → ℝ} (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r)
  (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0))
  (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r) (hκ_lt : ∀ n, κ_seq n < δ / Real.sqrt d)
  (w_seq : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
  (hw_seq : ∀ n, IsPartialAreaWeights δ (κ_seq n) (o_seq n) (w_seq n))
  (u : C2Space T (SpatialLp d Ω))
  (hu : IsSecondOrderMemorySol hT.le ρ (contOperator th hω.toIsAdmissibleKernel hT Ω) b u₀ v₀ u)
  (u_d : ∀ n, C2Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (hu_d : ∀ n, IsSecondOrderMemorySol hT.le ρ
    (discrWeightedOperatorC0 hT.le th (w_seq n) ωBar hΩ_bdd (hκ_seq n) (o_seq n))
    (b_d n) (u₀_d n) (v₀_d n) (u_d n))
include hωBar_nn hωBar_anti hωBar_eq hκ_lt hw_seq hu hu_d

/-- Convergence of the partial-area-weighted semi-discrete second-order solutions in
$C^1([0, T], L^\infty(\Omega)^d)$ as $\kappa_n \to 0^+$. -/
theorem tendsto_weightedSemiDiscreteSol_c1 (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n ↦
        ‖u.toC1Space - embedOpC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      atTop (nhds 0) := by
  simp_rw [embedOpC1_def]; exact tendsto_c1_sub_embed_of_discrRhsErr hT hρ
    (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hu hu_d
    (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
    (fun n ↦ weightedDiscrRhsAlpha_nonneg th hω (hκ_seq n).le) (fun n t ↦ by
      rw [discrWeightedOperatorC0_def]
      exact norm_contOperator_historyShift_sub_embed_weighted_le hd th hω hT hΩ_meas hΩ_bdd
        (hκ_seq n) (o_seq n) hωBar_nn hωBar_anti hωBar_eq (hκ_lt n) (w_seq n) (hw_seq n) _ _ t)
    hu₀_tend hv₀_tend (by simpa only [← embedOpC0_eq_comp] using hb_tend)
    (by simpa only [weightedDiscrRhsAlpha_def] using tendsto_mul_seq_zero hκ_tend)

/-- Linear $O(\kappa_n)$ convergence rate of the partial-area-weighted semi-discrete second-order
solutions in $C^1([0, T], L^\infty(\Omega)^d)$. -/
theorem isBigO_weightedSemiDiscreteSol_c1
    (hu₀_O : (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      =O[atTop] κ_seq) :
    (fun n ↦
        ‖u.toC1Space - embedOpC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      =O[atTop] κ_seq := by
  simp_rw [embedOpC1_def]; exact isBigO_c1_sub_embed_of_discrRhsErr hT hρ
    (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hu hu_d
    (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
    (fun n ↦ weightedDiscrRhsAlpha_nonneg th hω (hκ_seq n).le) (fun n t ↦ by
      rw [discrWeightedOperatorC0_def]
      exact norm_contOperator_historyShift_sub_embed_weighted_le hd th hω hT hΩ_meas hΩ_bdd
        (hκ_seq n) (o_seq n) hωBar_nn hωBar_anti hωBar_eq (hκ_lt n) (w_seq n) (hw_seq n) _ _ t)
    hu₀_O hv₀_O (by simpa only [← embedOpC0_eq_comp] using hb_O)
    ((isBigO_refl κ_seq atTop).const_mul_left (weightedDiscrRhsAlphaConst d th δ ω))

end WeightedC1

end MainTheorems

end ConvergenceTheorems

end Papers.arxiv_2610_13355
