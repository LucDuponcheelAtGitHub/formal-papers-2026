module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness or
   uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.ClarkeConservative
public import Papers.arxiv_2603_26503.ClarkeKKT
public import Papers.arxiv_2603_26503.ConicKKT
public import Papers.arxiv_2603_26503.DefinableConservative
public import Papers.arxiv_2603_26503.Defs
public import Papers.arxiv_2603_26503.ValueRegularity

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Primal-Dual Multiplier Existence, Regularity, and Closed Graph of ASM Outputs

Establishes nonemptiness of conic KKT multipliers and adjoint state outputs via joint penalization,
local boundedness of primal-dual solutions (Proposition 4.6, `paper.tex:750–752`), the Lagrangian
value identity (Remark 4.7, Eq. (4.6), `paper.tex:773–783`), and closed-graph / local boundedness
regularity of `multMap`, `primalDualSol`, and `asmOutputSet` for `arXiv:2603.26503` (2026-04-22
snapshot) under standard Lean axioms.

## Main declarations

- `nonempty_multMap_of_hasRCQ`, `nonempty_primalDualSol_of_standingAssumptions`,
  `nonempty_asmOutputSet_of_standingAssumptions`: existence of KKT multipliers and ASM outputs.
- `isLocallyBoundedMap_primalDualSol`, `hasClosedGraph_multMap`,
  `hasClosedGraph_primalDualSol`: local boundedness and closed-graph regularity (Proposition 4.6).
- `isLocallyBoundedMap_asmOutputSet`, `hasClosedGraph_asmOutputSet`: Marchaud regularity of
  `asmOutputSet`.
- `valueFun_eq_lagrangian_of_mem_primalDualSol`: Lagrangian value identity (Remark 4.7, Eq. (4.6)).

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Proposition 4.6 (`paper.tex:750–752`), Remark 4.7 / Equation (4.6) (`paper.tex:773–783`),
    Equation (4.7) (`paper.tex:822–824`), Theorem 4.9 (`paper.tex:833–845`).
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section ConicRegularity

private lemma clarkeGradSubdiff_snd_fst_eq_zero {n q : ℕ} {h : Eucl q → ℝ}
    {z₀ w : JointSpace n q}
    (hw : w ∈ VariationalAnalysis.clarkeGradSubdiff (fun z : JointSpace n q ↦ h z.snd) z₀) :
    w.fst = 0 := by
  have hle : ∀ v : Eucl n, ⟪w.fst, v⟫_ℝ ≤ 0 := by
    intro v
    have hcd := VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hw (toJoint v 0)
    have hdir : VariationalAnalysis.clarkeDirDeriv (fun z : JointSpace n q ↦ h z.snd) z₀
        (toJoint v 0) ≤ (0 : ℝ) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [sub_self, zero_div]
    have hinner : (⟪w, toJoint v 0⟫_ℝ : EReal) ≤ (0 : ℝ) := hcd.trans hdir
    rw [← toJoint_fst_snd w, toJoint_inner, inner_zero_right, add_zero] at hinner
    exact EReal.coe_le_coe_iff.mp hinner
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left]
  have h1 := hle v
  have h2 := hle (-v)
  rw [inner_neg_right] at h2
  linarith

private lemma partialField_convexHull_subset {n q : ℕ}
    {D_F : JointSpace n q → Set (JointSpace n q)} (x : Eucl n) (θ : Eucl q) :
    partialField (fun z ↦ _root_.convexHull ℝ (D_F z)) x θ ⊆
      _root_.convexHull ℝ (partialField D_F x θ) := by
  let proj₁ : JointSpace n q →ₗ[ℝ] Eucl n :=
    ((ContinuousLinearMap.fst ℝ (Eucl n) (Eucl q)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).toContinuousLinearMap).toLinearMap
  intro v hv
  rw [mem_partialField_iff] at hv
  obtain ⟨w, hw⟩ := hv
  have himg : proj₁ (toJoint v w) ∈ proj₁ '' _root_.convexHull ℝ (D_F (toJoint x θ)) :=
    ⟨toJoint v w, hw, rfl⟩
  rw [LinearMap.image_convexHull] at himg
  have hv_eq : proj₁ (toJoint v w) = v := rfl
  rw [hv_eq] at himg
  have hsub : proj₁ '' D_F (toJoint x θ) ⊆ partialField D_F x θ := by
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_partialField_iff]
    have heq : toJoint (proj₁ g) g.snd = g := rfl
    exact ⟨g.snd, heq.symm ▸ hg⟩
  exact convexHull_mono hsub himg

private lemma locallyLipschitz_snd_of_locallyLipschitz {n q : ℕ} {h : Eucl q → ℝ}
    (hh : LocallyLipschitz h) :
    LocallyLipschitz (fun z : JointSpace n q ↦ h z.snd) := by
  let proj₂ : JointSpace n q →L[ℝ] Eucl q :=
    (ContinuousLinearMap.snd ℝ (Eucl n) (Eucl q)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).toContinuousLinearMap
  have hproj₂_lip : LipschitzWith 1 proj₂ :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact WithLp.norm_snd_le (x := z₁ - z₂)
  exact hh.comp hproj₂_lip.locallyLipschitz

private lemma clarkeDirDeriv_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : F → ℝ} (Φ : E ≃ₗᵢ[ℝ] F) (z d : E) :
    VariationalAnalysis.clarkeDirDeriv (g ∘ Φ) z d =
      VariationalAnalysis.clarkeDirDeriv g (Φ z) (Φ d) := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
  let Ψ : (E × ℝ) → (F × ℝ) := fun p ↦ (Φ p.1, p.2)
  let Ψ_inv : (F × ℝ) → (E × ℝ) := fun q ↦ (Φ.symm q.1, q.2)
  have hΨ_lim : Tendsto Ψ (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Φ z) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (Φ.continuous.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
  have hΨ_inv_lim : Tendsto Ψ_inv (𝓝 (Φ z) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) := by
    have h : Tendsto (fun q : F × ℝ ↦ (Φ.symm q.1, q.2))
        (𝓝 (Φ z) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Φ.symm (Φ z)) ×ˢ 𝓝[>] (0 : ℝ)) :=
      ((Φ.symm.continuous.tendsto (Φ z)).comp tendsto_fst).prodMk tendsto_snd
    rwa [LinearIsometryEquiv.symm_apply_apply] at h
  have h1 : Filter.limsup (fun p : E × ℝ ↦
      (((g (Φ (p.1 + p.2 • d)) - g (Φ p.1)) / p.2 : ℝ) : EReal)) (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) ≤
      Filter.limsup (fun q : F × ℝ ↦
        (((g (q.1 + q.2 • Φ d) - g q.1) / q.2 : ℝ) : EReal)) (𝓝 (Φ z) ×ˢ 𝓝[>] (0 : ℝ)) := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun b hb ↦ ?_
    have hcomp := hΨ_lim.eventually hb
    refine hcomp.mono fun p hp ↦ ?_
    simpa [Ψ, map_add, map_smul] using hp
  have h2 : Filter.limsup (fun q : F × ℝ ↦
      (((g (q.1 + q.2 • Φ d) - g q.1) / q.2 : ℝ) : EReal)) (𝓝 (Φ z) ×ˢ 𝓝[>] (0 : ℝ)) ≤
      Filter.limsup (fun p : E × ℝ ↦
        (((g (Φ (p.1 + p.2 • d)) - g (Φ p.1)) / p.2 : ℝ) : EReal)) (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun b hb ↦ ?_
    have hcomp := hΨ_inv_lim.eventually hb
    refine hcomp.mono fun q hq ↦ ?_
    simpa [Ψ_inv, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply] using hq
  exact le_antisymm h1 h2

private lemma exists_clarke_kkt_and_asm_of_joint {n q m : ℕ}
    {P : ParamConicProgram n q m} {D_F : JointSpace n q → Set (JointSpace n q)}
    (hF_cons : IsPaperConservativeField P.objF D_F)
    (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty)
    (hbdd : IsLocallyBoundedMap P.primalSol)
    {θ : Eucl q} {x : Eucl n} (hx : x ∈ P.primalSol θ) :
    ∃ lam ∈ P.coneK.polar,
      ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 ∧
      (∃ u : Eucl q, toJoint 0 u ∈
        _root_.convexHull ℝ (D_F (toJoint x θ)) +
          ({(fderiv ℝ P.conC (toJoint x θ)).adjoint lam} : Set (JointSpace n q))) := by
  have hF_lip : LocallyLipschitz P.objF := (isPaperConservativeField_iff.mp hF_cons).1
  have hf_lip : LocallyLipschitz P.valueFun :=
    locallyLipschitz_valueFun hF_lip hC hRCQ hne hbdd
  let Φ : Eucl (n + q) ≃ₗᵢ[ℝ] JointSpace n q := (euclAddIso n q).symm
  let Φ_dom : JointSpace (n + q) 0 ≃ₗᵢ[ℝ] JointSpace n q :=
    { toFun := fun z ↦ Φ z.fst
      invFun := fun w ↦ toJoint (Φ.symm w) 0
      map_add' := fun z₁ z₂ ↦ by rw [WithLp.add_fst, map_add]
      map_smul' := fun c z ↦ by rw [WithLp.smul_fst, RingHom.id_apply, map_smul]
      left_inv := fun z ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (by simp [Φ]) (by ext i; exact Fin.elim0 i)
      right_inv := fun w ↦ by simp [Φ]
      norm_map' := fun z ↦ by
        have hz0 : z.snd = 0 := by ext i; exact Fin.elim0 i
        have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 := by
          have h := norm_toJoint_sq z.fst z.snd
          rw [toJoint_fst_snd, hz0, norm_zero, zero_pow two_ne_zero, add_zero] at h
          exact h
        have hn : ‖z‖ = ‖z.fst‖ := by nlinarith [norm_nonneg z, norm_nonneg z.fst]
        change ‖Φ z.fst‖ = ‖z‖
        rw [Φ.norm_map, hn] }
  let fDiff : JointSpace n q → ℝ := fun z ↦ P.objF z - P.valueFun z.snd
  let P_joint : ParamConicProgram (n + q) 0 m := {
    objF := fDiff ∘ Φ_dom
    conC := P.conC ∘ Φ_dom
    coneK := P.coneK
  }
  have hfDiff_lip : LocallyLipschitz fDiff :=
    hF_lip.add (locallyLipschitz_snd_of_locallyLipschitz hf_lip).neg
  have hP_objF_lip : LocallyLipschitz P_joint.objF :=
    hfDiff_lip.comp Φ_dom.lipschitzWith.locallyLipschitz
  have hP_conC_cd : ContDiff ℝ 1 P_joint.conC :=
    hC.comp Φ_dom.toContinuousLinearEquiv.contDiff
  let xStar : Eucl (n + q) := euclAddIso n q (toJoint x θ)
  have hΦ_xStar : Φ_dom (toJoint xStar 0) = toJoint x θ := by
    simp [Φ_dom, Φ, xStar]
  have hxStar_sol : xStar ∈ P_joint.primalSol 0 := by
    rw [ParamConicProgram.mem_primalSol_iff, ParamConicProgram.mem_feasibleSet_iff]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · change P.conC (Φ_dom (toJoint xStar 0)) ∈ P.coneK
      rw [hΦ_xStar]
      exact ParamConicProgram.mem_feasibleSet_iff.mp (P.mem_primalSol_iff.mp hx).1
    · change fDiff (Φ_dom (toJoint xStar 0)) ≤ fDiff (Φ_dom (toJoint y 0))
      rw [hΦ_xStar]
      have hx_val : P.objF (toJoint x θ) = P.valueFun θ :=
        (P.valueFun_eq_of_mem_primalSol hx).symm
      have hfDiff_x : fDiff (toJoint x θ) = 0 := by simp [fDiff, hx_val]
      have hy_feas : (Φ_dom (toJoint y 0)).fst ∈ P.feasibleSet (Φ_dom (toJoint y 0)).snd := by
        have hy' := ParamConicProgram.mem_feasibleSet_iff.mp hy
        rw [ParamConicProgram.mem_feasibleSet_iff, toJoint_fst_snd]
        exact hy'
      have hy_le : P.valueFun (Φ_dom (toJoint y 0)).snd ≤ P.objF (Φ_dom (toJoint y 0)) := by
        simpa [toJoint_fst_snd] using
          P.valueFun_le_of_mem_feasibleSet (hne _) hy_feas
      dsimp only [fDiff]
      linarith
  have hΦ_fderiv : ∀ lam : Eucl m,
      (partialFDerivX P_joint.conC xStar 0).adjoint lam =
        euclAddIso n q ((fderiv ℝ P.conC (toJoint x θ)).adjoint lam) := fun lam ↦ by
    have hcomp_eq : (fun x' : Eucl (n + q) ↦ P_joint.conC (toJoint x' 0)) =
        fun x' ↦ P.conC (Φ x') := by
      ext x'; simp [P_joint, Φ_dom]
    have hfd : partialFDerivX P_joint.conC xStar 0 =
        (fderiv ℝ P.conC (toJoint x θ)).comp Φ.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [partialFDerivX_def, hcomp_eq]
      have hΦx : Φ xStar = toJoint x θ := by simp [Φ, xStar]
      have hC_at : HasFDerivAt P.conC (fderiv ℝ P.conC (toJoint x θ)) (Φ xStar) := by
        rw [hΦx]
        exact (hC.differentiable one_ne_zero (toJoint x θ)).hasFDerivAt
      have h1 := hC_at.comp xStar
        (show HasFDerivAt Φ Φ.toContinuousLinearEquiv.toContinuousLinearMap xStar from
          Φ.toContinuousLinearEquiv.hasFDerivAt)
      exact h1.fderiv
    rw [hfd]
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
    have hadj := LinearIsometryEquiv.inner_map_eq_flip (euclAddIso n q)
      ((fderiv ℝ P.conC (toJoint x θ)).adjoint lam) u
    change ⟪euclAddIso n q ((fderiv ℝ P.conC (toJoint x θ)).adjoint lam), u⟫_ℝ =
      ⟪(fderiv ℝ P.conC (toJoint x θ)).adjoint lam, (euclAddIso n q).symm u⟫_ℝ at hadj
    change ⟪lam, (fderiv ℝ P.conC (toJoint x θ)) (Φ u)⟫_ℝ =
      ⟪euclAddIso n q ((fderiv ℝ P.conC (toJoint x θ)).adjoint lam), u⟫_ℝ
    rw [hadj]
    change ⟪lam, (fderiv ℝ P.conC (toJoint x θ)) (Φ u)⟫_ℝ =
      ⟪(fderiv ℝ P.conC (toJoint x θ)).adjoint lam, Φ u⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hxStar_rcq : P_joint.HasRCQ xStar 0 := by
    rw [ParamConicProgram.hasRCQ_iff]
    refine ⟨ParamConicProgram.mem_feasibleSet_iff.mp (P_joint.mem_primalSol_iff.mp hxStar_sol).1,
      fun lam hpol hcomp hadj ↦ ?_⟩
    rw [hΦ_fderiv] at hadj
    have hadj0 : (fderiv ℝ P.conC (toJoint x θ)).adjoint lam = 0 :=
      (euclAddIso n q).injective (hadj.trans (map_zero _).symm)
    have hcon_eq : P_joint.conC (toJoint xStar 0) = P.conC (toJoint x θ) := by
      change P.conC (Φ_dom (toJoint xStar 0)) = P.conC (toJoint x θ)
      rw [hΦ_xStar]
    rw [hcon_eq] at hcomp
    exact jointRCQ_of_hasRCQ hC (hRCQ θ x (P.mem_primalSol_iff.mp hx).1) lam hpol hcomp hadj0
  obtain ⟨lam, hpol, hcomp, h0_mem⟩ :=
    exists_clarke_kkt_multiplier_of_mem_primalSol hP_objF_lip hP_conC_cd hxStar_sol hxStar_rcq
  have hcomp' : ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 := by
    have heq : P_joint.conC (toJoint xStar 0) = P.conC (toJoint x θ) := by
      change P.conC (Φ_dom (toJoint xStar 0)) = P.conC (toJoint x θ)
      rw [hΦ_xStar]
    rwa [heq] at hcomp
  obtain ⟨v, hv_sub, w0, hw0, hv_eq⟩ := Set.mem_add.mp h0_mem
  rw [Set.mem_singleton_iff] at hw0
  subst hw0
  rw [mem_partialClarkeSubdiff_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    at hv_sub
  have hve_eq : (fun x' : Eucl (n + q) ↦ P_joint.objF (toJoint x' 0)) = fDiff ∘ Φ := rfl
  have hv_mem : Φ v ∈ VariationalAnalysis.clarkeGradSubdiff fDiff (toJoint x θ) := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro d
    have h1 := hv_sub (Φ.symm d)
    rw [hve_eq, clarkeDirDeriv_comp_linearIsometryEquiv Φ xStar (Φ.symm d)] at h1
    have hΦx : Φ xStar = toJoint x θ := by simp [Φ, xStar]
    rw [hΦx, Φ.apply_symm_apply] at h1
    have hin : ⟪v, Φ.symm d⟫_ℝ = ⟪Φ v, d⟫_ℝ := by
      simpa using (Φ.inner_map_map v (Φ.symm d)).symm
    rwa [hin] at h1
  have hfDiff_eq : fDiff = P.objF + fun z : JointSpace n q ↦ -P.valueFun z.snd := rfl
  rw [hfDiff_eq] at hv_mem
  have hv_sum := VariationalAnalysis.clarkeGradSubdiff_add_subset
    ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hF_lip)
      (toJoint x θ))
    ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
      (locallyLipschitz_snd_of_locallyLipschitz hf_lip).neg) (toJoint x θ))
    hv_mem
  obtain ⟨g, hg_mem, h2, hh2_mem, hg_eq⟩ := Set.mem_add.mp hv_sum
  have hg_conv : g ∈ _root_.convexHull ℝ (D_F (toJoint x θ)) :=
    clarkeGradSubdiff_subset_convexHull_of_conservative hF_cons (toJoint x θ) hg_mem
  have hh2_fst : h2.fst = 0 :=
    clarkeGradSubdiff_snd_fst_eq_zero
      (show h2 ∈ VariationalAnalysis.clarkeGradSubdiff
        (fun z : JointSpace n q ↦ (-P.valueFun) z.snd) (toJoint x θ) from hh2_mem)
  have hΦv_eq : Φ v = -(fderiv ℝ P.conC (toJoint x θ)).adjoint lam := by
    have hneg : v = -(partialFDerivX P_joint.conC xStar 0).adjoint lam :=
      eq_neg_of_add_eq_zero_left hv_eq
    rw [hneg, map_neg, hΦ_fderiv]
    simp [Φ]
  refine ⟨lam, hpol, hcomp', -h2.snd, ?_⟩
  rw [Set.mem_add]
  refine ⟨g, hg_conv, (fderiv ℝ P.conC (toJoint x θ)).adjoint lam, rfl, ?_⟩
  have heq_zero : g + h2 + (fderiv ℝ P.conC (toJoint x θ)).adjoint lam = 0 := by
    rw [hg_eq, hΦv_eq, neg_add_cancel]
  have h2_eq : h2 = toJoint 0 h2.snd := by
    conv_lhs => rw [← toJoint_fst_snd h2, hh2_fst]
  rw [h2_eq] at heq_zero
  have heq_sum : g + (fderiv ℝ P.conC (toJoint x θ)).adjoint lam = -toJoint 0 h2.snd := by
    have : g + toJoint 0 h2.snd + (fderiv ℝ P.conC (toJoint x θ)).adjoint lam =
        (g + (fderiv ℝ P.conC (toJoint x θ)).adjoint lam) + toJoint 0 h2.snd := by abel
    rw [this] at heq_zero
    exact eq_neg_of_add_eq_zero_left heq_zero
  rw [heq_sum, ← toJoint_neg, neg_zero]

/-- Existence of a KKT Lagrange multiplier at any primal solution under `StandingAssumptions`
(Proposition 4.6, `paper.tex:750–752`). -/
theorem nonempty_multMap_of_hasRCQ {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) {θ : EuclideanSpace ℝ (Fin q)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalSol θ) :
    (P.multMap D_F x θ).Nonempty := by
  rw [standingAssumptions_iff] at h
  obtain ⟨lam, hpol, hcomp, u, hu⟩ := exists_clarke_kkt_and_asm_of_joint
    h.1 h.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 hx
  obtain ⟨g, hg, w1, hw1, hgeq⟩ := Set.mem_add.mp hu
  rw [Set.mem_singleton_iff] at hw1
  subst hw1
  have hadj_x : g.fst + (partialFDerivX P.conC x θ).adjoint lam = 0 := by
    have h0 := congrArg (fun z : JointSpace n q ↦ z.fst) hgeq
    rw [toJoint_fst, WithLp.add_fst,
      fderiv_adjoint_eq_toJoint ((h.2.2.2.1.differentiable one_ne_zero) (toJoint x θ)),
      toJoint_fst] at h0
    exact h0
  have hgfst : g.fst ∈ _root_.convexHull ℝ (partialField D_F x θ) :=
    partialField_convexHull_subset x θ (by
      rw [mem_partialField_iff]
      exact ⟨g.snd, by simpa only [toJoint_fst_snd] using hg⟩)
  refine ⟨lam, ?_⟩
  rw [ParamConicProgram.mem_multMap_iff]
  refine ⟨hpol, hcomp, ?_⟩
  exact Set.mem_add.mpr ⟨g.fst, hgfst, (partialFDerivX P.conC x θ).adjoint lam,
    Set.mem_singleton _, hadj_x⟩

/-- Nonemptiness of the primal-dual solution map `P.primalDualSol D_F` under
`StandingAssumptions` (Proposition 4.6, `paper.tex:750–752`). -/
theorem nonempty_primalDualSol_of_standingAssumptions {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) (θ : EuclideanSpace ℝ (Fin q)) :
    (P.primalDualSol D_F θ).Nonempty := by
  obtain ⟨x, hx⟩ := (standingAssumptions_iff.mp h).2.2.2.2.2.2.2.1 θ
  obtain ⟨lam, hlam⟩ := nonempty_multMap_of_hasRCQ h hx
  rw [Set.Nonempty]
  refine ⟨WithLp.toLp 2 (x, lam), ?_⟩
  rw [ParamConicProgram.mem_primalDualSol_iff]
  exact ⟨hx, hlam⟩

/-- Nonemptiness of the adjoint state output set `P.asmOutputSet D_F` under
`StandingAssumptions` (Proposition 4.6, `paper.tex:750–752`, Theorem 4.9, `paper.tex:833–845`). -/
theorem nonempty_asmOutputSet_of_standingAssumptions {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) (θ : EuclideanSpace ℝ (Fin q)) :
    (P.asmOutputSet D_F θ).Nonempty := by
  have hs := standingAssumptions_iff.mp h
  obtain ⟨x, hx⟩ := hs.2.2.2.2.2.2.2.1 θ
  obtain ⟨lam, hpol, hcomp, u, hu⟩ := exists_clarke_kkt_and_asm_of_joint
    hs.1 hs.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2 hx
  obtain ⟨g, hg, w1, hw1, hgeq⟩ := Set.mem_add.mp hu
  rw [Set.mem_singleton_iff] at hw1
  subst hw1
  have hadj_x : g.fst + (partialFDerivX P.conC x θ).adjoint lam = 0 := by
    have h0 := congrArg (fun z : JointSpace n q ↦ z.fst) hgeq
    rw [toJoint_fst, WithLp.add_fst,
      fderiv_adjoint_eq_toJoint ((hs.2.2.2.1.differentiable one_ne_zero) (toJoint x θ)),
      toJoint_fst] at h0
    exact h0
  have hgfst : g.fst ∈ _root_.convexHull ℝ (partialField D_F x θ) :=
    partialField_convexHull_subset x θ (by
      rw [mem_partialField_iff]
      exact ⟨g.snd, by simpa only [toJoint_fst_snd] using hg⟩)
  refine ⟨u, ?_⟩
  rw [ParamConicProgram.mem_asmOutputSet_iff]
  refine ⟨x, lam, ?_, hu⟩
  rw [ParamConicProgram.mem_primalDualSol_iff, ParamConicProgram.mem_multMap_iff]
  refine ⟨hx, hpol, hcomp, ?_⟩
  exact Set.mem_add.mpr ⟨g.fst, hgfst, (partialFDerivX P.conC x θ).adjoint lam,
    Set.mem_singleton _, hadj_x⟩

/-- Lagrangian value identity along primal-dual KKT solutions (Remark 4.7, Eq. (4.6),
`paper.tex:773–783`): for all `(x, λ) ∈ P.primalDualSol D_F θ`,
`P.valueFun θ = P.objF (toJoint x θ)` and `P.objF (toJoint x θ) = P.lagrangian x λ θ`. -/
theorem valueFun_eq_lagrangian_of_mem_primalDualSol {n q m : ℕ}
    {P : ParamConicProgram n q m} {D_F : JointSpace n q → Set (JointSpace n q)}
    {θ : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hpd : WithLp.toLp 2 (x, lam) ∈ P.primalDualSol D_F θ) :
    P.valueFun θ = P.objF (toJoint x θ) ∧ P.objF (toJoint x θ) = P.lagrangian x lam θ := by
  rw [ParamConicProgram.mem_primalDualSol_iff, ParamConicProgram.mem_multMap_iff] at hpd
  have hcomp : ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 := hpd.2.2.1
  refine ⟨P.valueFun_eq_of_mem_primalSol hpd.1, ?_⟩
  rw [ParamConicProgram.lagrangian_def, hcomp, add_zero]

private lemma isLocallyBoundedMap_partialField {n q : ℕ}
    {D_F : JointSpace n q → Set (JointSpace n q)} (hbdd : IsLocallyBoundedMap D_F) :
    IsLocallyBoundedMap (fun p : Eucl n × Eucl q ↦ partialField D_F p.1 p.2) := by
  rw [isLocallyBoundedMap_iff] at hbdd ⊢
  rintro ⟨x, θ⟩
  obtain ⟨U, hU, M, hM0, hM⟩ := hbdd (toJoint x θ)
  refine ⟨(fun p : Eucl n × Eucl q ↦ toJoint p.1 p.2) ⁻¹' U,
    continuous_toJoint.continuousAt.preimage_mem_nhds hU, M, hM0, fun ⟨x', θ'⟩ hp v hv ↦ ?_⟩
  rw [mem_partialField_iff] at hv
  obtain ⟨w, hw⟩ := hv
  exact (WithLp.norm_fst_le (x := toJoint v w)).trans (hM (toJoint x' θ') hp (toJoint v w) hw)

private lemma hasClosedGraph_partialField {n q : ℕ}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (hbdd : IsLocallyBoundedMap D_F) (hcl : HasClosedGraphMap D_F) :
    HasClosedGraphMap (fun p : Eucl n × Eucl q ↦ partialField D_F p.1 p.2) := by
  rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
  intro p q_lim hp hlim
  rw [Prod.tendsto_iff, Prod.tendsto_iff] at hlim
  obtain ⟨⟨hx, hθ⟩, hv⟩ := hlim
  rw [isLocallyBoundedMap_iff] at hbdd
  obtain ⟨U, hU, M, _, hM⟩ := hbdd (toJoint q_lim.1.1 q_lim.1.2)
  have hjoint_lim : Tendsto (fun k ↦ toJoint (p k).1.1 (p k).1.2) atTop
      (𝓝 (toJoint q_lim.1.1 q_lim.1.2)) :=
    continuous_toJoint.tendsto _ |>.comp (hx.prodMk_nhds hθ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hjoint_lim.eventually hU)
  have hw_ex : ∀ k : ℕ, ∃ w : Eucl q, toJoint (p k).2 w ∈ D_F (toJoint (p k).1.1 (p k).1.2) :=
    fun k ↦ (mem_partialField_iff).mp (hp k)
  choose wSeq hw_mem using hw_ex
  have hw_ball : ∀ k : ℕ, wSeq (k + N) ∈ closedBall (0 : Eucl q) M := fun k ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (WithLp.norm_snd_le (x := toJoint (p (k + N)).2 (wSeq (k + N)))).trans
      (hM _ (hN (k + N) (Nat.le_add_left N k)) _ (hw_mem (k + N)))
  obtain ⟨wBar, _, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_closedBall (0 : Eucl q) M).tendsto_subseq hw_ball
  rw [hasClosedGraphMap_iff] at hcl
  have hjoint_sub := hjoint_lim.comp (tendsto_add_atTop_nat N |>.comp hφ_mono.tendsto_atTop)
  have hv_sub := hv.comp (tendsto_add_atTop_nat N |>.comp hφ_mono.tendsto_atTop)
  have hmem_lim : toJoint q_lim.2 wBar ∈ D_F (toJoint q_lim.1.1 q_lim.1.2) :=
    hcl.mem_of_tendsto (hjoint_sub.prodMk_nhds (continuous_toJoint.tendsto _ |>.comp
      (hv_sub.prodMk_nhds hw_lim))) (Eventually.of_forall fun k ↦ hw_mem (φ k + N))
  exact (mem_partialField_iff).mpr ⟨wBar, hmem_lim⟩

private lemma isLocallyBoundedMap_convexHull_partialField {n q : ℕ}
    {D_F : JointSpace n q → Set (JointSpace n q)} (hbdd : IsLocallyBoundedMap D_F) :
    IsLocallyBoundedMap
      (fun p : Eucl n × Eucl q ↦ _root_.convexHull ℝ (partialField D_F p.1 p.2)) :=
  (isLocallyBoundedMap_partialField hbdd).convexHull

/-- Local boundedness of the primal-dual solution map `P.primalDualSol D_F` (Proposition 4.6,
`paper.tex:750–752`). -/
theorem isLocallyBoundedMap_primalDualSol {n q m : ℕ} {P : ParamConicProgram n q m}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (hbdd_DF : IsLocallyBoundedMap D_F)
    (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hbdd_solp : IsLocallyBoundedMap P.primalSol) :
    IsLocallyBoundedMap (P.primalDualSol D_F) := by
  rw [isLocallyBoundedMap_iff]
  intro θStar
  by_contra hnot
  push Not at hnot
  obtain ⟨U₀, hU₀, M₀, hM₀, hbdd₀⟩ := isLocallyBoundedMap_iff.mp hbdd_solp θStar
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀
  have hex : ∀ k : ℕ, ∃ (θ : Eucl q) (p : WithLp 2 (Eucl n × Eucl m)),
      θ ∈ Metric.ball θStar (min r₀ (1 / ((k : ℝ) + 1))) ∧
      p ∈ P.primalDualSol D_F θ ∧ (k : ℝ) + M₀ + 1 < ‖p‖ := fun k ↦ by
    have hk_pos : 0 < min r₀ (1 / ((k : ℝ) + 1)) := lt_min hr₀ (by positivity)
    obtain ⟨θ, hθ, p, hp, hgt⟩ :=
      hnot (Metric.ball θStar (min r₀ (1 / ((k : ℝ) + 1))))
        (Metric.ball_mem_nhds θStar hk_pos) ((k : ℝ) + M₀ + 1) (by positivity)
    exact ⟨θ, p, hθ, hp, hgt⟩
  choose θSeq pSeq hθ_ball hp_mem hp_gt using hex
  have hθ_lim : Tendsto θSeq atTop (𝓝 θStar) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.mp (hθ_ball k)).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_cb : ∀ k : ℕ, (pSeq k).fst ∈ Metric.closedBall (0 : Eucl n) M₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hθU : θSeq k ∈ U₀ := hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hθ_ball k))
    exact hbdd₀ (θSeq k) hθU (pSeq k).fst (P.mem_primalDualSol_iff.mp (hp_mem k)).1
  have hlam_ge : ∀ k : ℕ, (k : ℝ) + 1 < ‖(pSeq k).snd‖ := fun k ↦ by
    have htri : ‖pSeq k‖ ≤ ‖(pSeq k).fst‖ + ‖(pSeq k).snd‖ := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (pSeq k)
      nlinarith [norm_nonneg (pSeq k), norm_nonneg (pSeq k).fst, norm_nonneg (pSeq k).snd]
    have hx_le : ‖(pSeq k).fst‖ ≤ M₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_cb k
    linarith [hp_gt k]
  obtain ⟨xBar, _, φ, hφ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : Eucl n) M₀).tendsto_subseq hx_cb
  have hθ_sub := hθ_lim.comp hφ_mono.tendsto_atTop
  have hv_ex : ∀ k : ℕ, ∃ v ∈ _root_.convexHull ℝ (partialField D_F (pSeq (φ k)).fst (θSeq (φ k))),
      v + (partialFDerivX P.conC (pSeq (φ k)).fst (θSeq (φ k))).adjoint (pSeq (φ k)).snd = 0 := by
    intro k
    have hmult := (P.mem_primalDualSol_iff.mp (hp_mem (φ k))).2
    rw [ParamConicProgram.mem_multMap_iff] at hmult
    obtain ⟨v, hv, w1, hw1, heq⟩ := Set.mem_add.mp hmult.2.2
    rw [Set.mem_singleton_iff] at hw1
    subst hw1
    exact ⟨v, hv, heq⟩
  choose vSeq hv_mem hv_eq using hv_ex
  have hjoint_sub : Tendsto (fun k ↦ ((pSeq (φ k)).fst, θSeq (φ k))) atTop (𝓝 (xBar, θStar)) :=
    hx_lim.prodMk_nhds hθ_sub
  obtain ⟨U_v, hU_v, M_v, _, hM_v⟩ :=
    isLocallyBoundedMap_iff.mp (isLocallyBoundedMap_convexHull_partialField hbdd_DF) (xBar, θStar)
  obtain ⟨N_v, hN_v⟩ := eventually_atTop.mp (hjoint_sub.eventually hU_v)
  let α : ℕ → Eucl m := fun k ↦ (‖(pSeq (φ k)).snd‖)⁻¹ • (pSeq (φ k)).snd
  have hα_norm : ∀ k : ℕ, ‖α k‖ = 1 := fun k ↦ by
    have hpos : 0 < ‖(pSeq (φ k)).snd‖ := by linarith [hlam_ge (φ k)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hα_cb : ∀ k : ℕ, α k ∈ Metric.closedBall (0 : Eucl m) 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hα_norm k]
  obtain ⟨αBar, _, ψ, hψ_mono, hα_lim⟩ :=
    (isCompact_closedBall (0 : Eucl m) 1).tendsto_subseq hα_cb
  have hαBar_norm : ‖αBar‖ = 1 :=
    tendsto_nhds_unique (hα_lim.norm) (by simp [hα_norm])
  have hmult_k : ∀ k : ℕ, (pSeq k).snd ∈ P.multMap D_F (pSeq k).fst (θSeq k) := fun k ↦
    (P.mem_primalDualSol_iff.mp (hp_mem k)).2
  have hα_pol : ∀ k : ℕ, α (ψ k) ∈ P.coneK.polar := fun k ↦
    P.coneK.polar.smul_mem (ParamConicProgram.mem_multMap_iff.mp (hmult_k (φ (ψ k)))).1
      (inv_nonneg.mpr (norm_nonneg _))
  have hαBar_pol : αBar ∈ P.coneK.polar :=
    P.coneK.polar.isClosed.mem_of_tendsto hα_lim (Eventually.of_forall hα_pol)
  have hθ_sub2 := hθ_sub.comp hψ_mono.tendsto_atTop
  have hx_sub2 := hx_lim.comp hψ_mono.tendsto_atTop
  have hC_lim : Tendsto (fun k ↦ P.conC (toJoint (pSeq (φ (ψ k))).fst (θSeq (φ (ψ k))))) atTop
      (𝓝 (P.conC (toJoint xBar θStar))) :=
    (hC.continuous.tendsto _).comp
      (continuous_toJoint.tendsto _ |>.comp (hx_sub2.prodMk_nhds hθ_sub2))
  have hxBar_feas : xBar ∈ P.feasibleSet θStar := by
    rw [ParamConicProgram.mem_feasibleSet_iff]
    exact P.coneK.isClosed.mem_of_tendsto hC_lim (Eventually.of_forall fun k ↦
      ParamConicProgram.mem_feasibleSet_iff.mp
        (P.mem_primalSol_iff.mp (P.mem_primalDualSol_iff.mp (hp_mem (φ (ψ k)))).1).1)
  have hcomp_k : ∀ k : ℕ,
      ⟪P.conC (toJoint (pSeq (φ (ψ k))).fst (θSeq (φ (ψ k)))), α (ψ k)⟫_ℝ = 0 := fun k ↦ by
    dsimp only [α]
    rw [real_inner_smul_right, real_inner_comm,
      (ParamConicProgram.mem_multMap_iff.mp (hmult_k (φ (ψ k)))).2.1, mul_zero]
  have hcomp_lim : ⟪P.conC (toJoint xBar θStar), αBar⟫_ℝ = 0 :=
    tendsto_nhds_unique (hC_lim.inner hα_lim) (by simp [hcomp_k])
  have hadj_lim : Tendsto (fun k ↦
      (partialFDerivX P.conC (pSeq (φ (ψ k))).fst (θSeq (φ (ψ k)))).adjoint (α (ψ k))) atTop
      (𝓝 ((partialFDerivX P.conC xBar θStar).adjoint αBar)) :=
    (continuous_partialFDerivX_adjoint hC).tendsto _ |>.comp
      (hx_sub2.prodMk_nhds (hθ_sub2.prodMk_nhds hα_lim))
  have hadj_zero_lim : Tendsto (fun k ↦
      (partialFDerivX P.conC (pSeq (φ (ψ k))).fst (θSeq (φ (ψ k)))).adjoint (α (ψ k))) atTop
      (𝓝 (0 : Eucl n)) := by
    have heq : ∀ k : ℕ, (partialFDerivX P.conC (pSeq (φ (ψ k))).fst
        (θSeq (φ (ψ k)))).adjoint (α (ψ k)) =
        -((‖(pSeq (φ (ψ k))).snd‖)⁻¹ • vSeq (ψ k)) := fun k ↦ by
      dsimp only [α]
      rw [map_smul, eq_neg_of_add_eq_zero_right (hv_eq (ψ k)), smul_neg]
    simp_rw [heq]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (g := fun k ↦ (‖(pSeq (φ (ψ k))).snd‖)⁻¹ * max M_v ‖vSeq (ψ k)‖)
        (fun _ ↦ norm_nonneg _) ?_ ?_
    · intro k
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (le_max_right M_v ‖vSeq (ψ k)‖)
        (inv_nonneg.mpr (norm_nonneg _))
    · have hinv : Tendsto (fun k ↦ (‖(pSeq (φ (ψ k))).snd‖)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp <| tendsto_atTop_mono (fun k ↦ (hlam_ge (φ (ψ k))).le) <| by
          have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact hadd.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hdiv : ∀ᶠ k in atTop,
          (‖(pSeq (φ (ψ k))).snd‖)⁻¹ * max M_v ‖vSeq (ψ k)‖ =
            (‖(pSeq (φ (ψ k))).snd‖)⁻¹ * M_v := by
        filter_upwards [eventually_ge_atTop N_v] with k hk
        have hv_le : ‖vSeq (ψ k)‖ ≤ M_v :=
          hM_v _ (hN_v (ψ k) (hk.trans (hψ_mono.id_le k))) _ (hv_mem (ψ k))
        rw [max_eq_left hv_le]
      exact Tendsto.congr' (hdiv.mono fun k hk ↦ hk.symm) (by simpa using hinv.mul_const M_v)
  have hadjBar0 : (partialFDerivX P.conC xBar θStar).adjoint αBar = 0 :=
    tendsto_nhds_unique hadj_lim hadj_zero_lim
  have hα0 := (ParamConicProgram.hasRCQ_iff.mp (hRCQ θStar xBar hxBar_feas)).2
    αBar hαBar_pol hcomp_lim hadjBar0
  rw [hα0, norm_zero] at hαBar_norm
  norm_num at hαBar_norm

/-- Closed-graph regularity of `P.multMap D_F` on `(x, θ) × λ`. -/
theorem hasClosedGraph_multMap {n q m : ℕ} {P : ParamConicProgram n q m}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (hbdd_DF : IsLocallyBoundedMap D_F) (hcl_DF : HasClosedGraphMap D_F)
    (hne_DF : ∀ z, (D_F z).Nonempty) (hC : ContDiff ℝ 1 P.conC) :
    HasClosedGraphMap
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin q)) ↦
        P.multMap D_F p.fst p.snd) := by
  have hconv_cl : IsClosed {q0 : (Eucl n × Eucl q) × Eucl n |
      q0.2 ∈ _root_.convexHull ℝ (partialField D_F q0.1.1 q0.1.2)} := by
    have hpf_map_cl : HasClosedGraphMap (fun p : Eucl n × Eucl q ↦ partialField D_F p.1 p.2) :=
      hasClosedGraph_partialField hbdd_DF hcl_DF
    have hpf_bdd : IsLocallyBoundedMap (fun p : Eucl n × Eucl q ↦ partialField D_F p.1 p.2) :=
      isLocallyBoundedMap_partialField hbdd_DF
    have hpf_ne : ∀ p : Eucl n × Eucl q, (partialField D_F p.1 p.2).Nonempty := fun ⟨x, θ⟩ ↦
      let ⟨g, hg⟩ := hne_DF (toJoint x θ)
      ⟨g.fst, (mem_partialField_iff).mpr ⟨g.snd, by simpa only [toJoint_fst_snd] using hg⟩⟩
    exact hasClosedGraphMap_iff.mp (hpf_map_cl.convexHull hpf_bdd hpf_ne)
  rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
  intro s sLim hs hlim
  rw [Prod.tendsto_iff] at hlim
  obtain ⟨hp, hlam⟩ := hlim
  have hx : Tendsto (fun k ↦ (s k).1.fst) atTop (𝓝 sLim.1.fst) :=
    ((ContinuousLinearMap.fst ℝ (Eucl n) (Eucl q)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).continuous).tendsto _ |>.comp hp
  have hθ : Tendsto (fun k ↦ (s k).1.snd) atTop (𝓝 sLim.1.snd) :=
    ((ContinuousLinearMap.snd ℝ (Eucl n) (Eucl q)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).continuous).tendsto _ |>.comp hp
  change sLim.2 ∈ P.multMap D_F sLim.1.fst sLim.1.snd
  rw [ParamConicProgram.mem_multMap_iff]
  refine ⟨P.coneK.polar.isClosed.mem_of_tendsto hlam
      (Eventually.of_forall fun k ↦ (ParamConicProgram.mem_multMap_iff.mp (hs k)).1), ?_, ?_⟩
  · have hC_lim : Tendsto (fun k ↦ P.conC (toJoint (s k).1.fst (s k).1.snd)) atTop
        (𝓝 (P.conC (toJoint sLim.1.fst sLim.1.snd))) :=
      (hC.continuous.tendsto _).comp (continuous_toJoint.tendsto _ |>.comp (hx.prodMk_nhds hθ))
    exact tendsto_nhds_unique (hlam.inner hC_lim) (by
      simp_rw [fun k ↦ (ParamConicProgram.mem_multMap_iff.mp (hs k)).2.1]
      exact tendsto_const_nhds)
  · have hadj_lim : Tendsto (fun k ↦
        -((partialFDerivX P.conC (s k).1.fst (s k).1.snd).adjoint (s k).2)) atTop
        (𝓝 (-((partialFDerivX P.conC sLim.1.fst sLim.1.snd).adjoint sLim.2))) :=
      ((continuous_partialFDerivX_adjoint hC).tendsto _ |>.comp
        (hx.prodMk_nhds (hθ.prodMk_nhds hlam))).neg
    have hmem_k : ∀ k : ℕ, -((partialFDerivX P.conC (s k).1.fst (s k).1.snd).adjoint (s k).2) ∈
        _root_.convexHull ℝ (partialField D_F (s k).1.fst (s k).1.snd) := fun k ↦ by
      have hk := (ParamConicProgram.mem_multMap_iff.mp (hs k)).2.2
      obtain ⟨v, hv, w1, hw1, heq⟩ := Set.mem_add.mp hk
      rw [Set.mem_singleton_iff] at hw1
      subst hw1
      have hv' : v = -((partialFDerivX P.conC (s k).1.fst (s k).1.snd).adjoint (s k).2) :=
        eq_neg_of_add_eq_zero_left heq
      rwa [← hv']
    have hmem_lim : -((partialFDerivX P.conC sLim.1.fst sLim.1.snd).adjoint sLim.2) ∈
        _root_.convexHull ℝ (partialField D_F sLim.1.fst sLim.1.snd) :=
      hconv_cl.mem_of_tendsto ((hx.prodMk_nhds hθ).prodMk_nhds hadj_lim)
        (Eventually.of_forall hmem_k)
    exact Set.mem_add.mpr ⟨_, hmem_lim, _, Set.mem_singleton _, neg_add_cancel _⟩

/-- Closed-graph regularity of `P.primalDualSol D_F` (Proposition 4.6, `paper.tex:750–752`). -/
theorem hasClosedGraph_primalDualSol {n q m : ℕ} {P : ParamConicProgram n q m}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (hF_cont : Continuous P.objF) (hbdd_DF : IsLocallyBoundedMap D_F)
    (hcl_DF : HasClosedGraphMap D_F) (hne_DF : ∀ z, (D_F z).Nonempty)
    (hC : ContDiff ℝ 1 P.conC) (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ) :
    HasClosedGraphMap (P.primalDualSol D_F) := by
  have hsol_cl := hasClosedGraphMap_iff.mp (hasClosedGraph_primalSol hF_cont hC hRCQ)
  have hmult_cl := hasClosedGraphMap_iff.mp (hasClosedGraph_multMap hbdd_DF hcl_DF hne_DF hC)
  rw [hasClosedGraphMap_iff]
  have heq : {p : Eucl q × WithLp 2 (Eucl n × Eucl m) | p.2 ∈ P.primalDualSol D_F p.1} =
      ((fun p : Eucl q × WithLp 2 (Eucl n × Eucl m) ↦ (p.1, p.2.fst)) ⁻¹'
        {r : Eucl q × Eucl n | r.2 ∈ P.primalSol r.1}) ∩
      ((fun p : Eucl q × WithLp 2 (Eucl n × Eucl m) ↦ (toJoint p.2.fst p.1, p.2.snd)) ⁻¹'
        {r : JointSpace n q × Eucl m | r.2 ∈ P.multMap D_F r.1.fst r.1.snd}) := by
    ext ⟨θ, p⟩; simp [ParamConicProgram.mem_primalDualSol_iff]
  rw [heq]
  have hfst_cont : Continuous (fun q0 : WithLp 2 (Eucl n × Eucl m) ↦ q0.fst) :=
    (ContinuousLinearMap.fst ℝ (Eucl n) (Eucl m)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl m)).continuous
  have hsnd_cont : Continuous (fun q0 : WithLp 2 (Eucl n × Eucl m) ↦ q0.snd) :=
    (ContinuousLinearMap.snd ℝ (Eucl n) (Eucl m)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl m)).continuous
  refine (hsol_cl.preimage (continuous_fst.prodMk (hfst_cont.comp continuous_snd))).inter
    (hmult_cl.preimage ((continuous_toJoint.comp
      ((hfst_cont.comp continuous_snd).prodMk continuous_fst)).prodMk
      (hsnd_cont.comp continuous_snd)))

/-- Local boundedness of `P.asmOutputSet D_F` under `StandingAssumptions`. -/
theorem isLocallyBoundedMap_asmOutputSet {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    IsLocallyBoundedMap (P.asmOutputSet D_F) := by
  have hs := standingAssumptions_iff.mp h
  have hF_cons := isPaperConservativeField_iff.mp hs.1
  have hbdd_pd := isLocallyBoundedMap_primalDualSol hF_cons.2.1 hs.2.2.2.1
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
  rw [isLocallyBoundedMap_iff]
  intro θStar
  obtain ⟨U₁, hU₁, M_pd, hM_pd0, hM_pd⟩ := isLocallyBoundedMap_iff.mp hbdd_pd θStar
  obtain ⟨δ₀, hδ₀, hU₁_ball⟩ := Metric.mem_nhds_iff.mp hU₁
  let r : ℝ := min (1 / 2) (δ₀ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ₀)
  let K_box : Set (JointSpace n q) :=
    (fun p : Eucl n × Eucl q ↦ toJoint p.1 p.2) ''
      (Metric.closedBall 0 M_pd ×ˢ Metric.closedBall θStar r)
  have hK_cpt : IsCompact K_box :=
    ((isCompact_closedBall (0 : Eucl n) M_pd).prod (isCompact_closedBall θStar r)).image
      continuous_toJoint
  have hbdd_conv : IsLocallyBoundedMap (fun z ↦ _root_.convexHull ℝ (D_F z)) :=
    hF_cons.2.1.convexHull
  have hex_M_DF : ∃ M_DF : ℝ, 0 ≤ M_DF ∧
      ∀ z ∈ K_box, ∀ g ∈ _root_.convexHull ℝ (D_F z), ‖g‖ ≤ M_DF := by
    have hcov : ∀ z : K_box, ∃ U ∈ 𝓝 z.1, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z' ∈ U, ∀ g ∈ _root_.convexHull ℝ (D_F z'), ‖g‖ ≤ M := fun z ↦
      isLocallyBoundedMap_iff.mp hbdd_conv z.1
    choose U_z hU_z M_z hM_z0 hM_z using hcov
    have hopen : ∀ z : K_box, ∃ V : Set (JointSpace n q), IsOpen V ∧ z.1 ∈ V ∧ V ⊆ U_z z :=
      fun z ↦ let ⟨V, hVU, hVo, hzV⟩ := _root_.mem_nhds_iff.mp (hU_z z); ⟨V, hVo, hzV, hVU⟩
    choose V_z hV_o hzV hV_sub using hopen
    obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun z : K_box ↦ V_z z) hV_o
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hzV ⟨x, hx⟩⟩
    by_cases hte : t.Nonempty
    · refine ⟨t.sup' hte M_z, (hM_z0 hte.choose).trans (Finset.le_sup' M_z hte.choose_spec),
        fun z hz g hg ↦ ?_⟩
      obtain ⟨w, hw, hzV_w⟩ := mem_iUnion₂.mp (ht hz)
      exact (hM_z w z (hV_sub w hzV_w) g hg).trans (Finset.le_sup' M_z hw)
    · rw [Finset.not_nonempty_iff_eq_empty] at hte
      exact ⟨0, le_rfl, fun z hz ↦ by have := ht hz; simp [hte] at this⟩
  obtain ⟨M_DF, hM_DF0, hM_DF⟩ := hex_M_DF
  have hadj_cont : Continuous (fun z : JointSpace n q ↦ (fderiv ℝ P.conC z).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (hs.2.2.2.1.continuous_fderiv one_ne_zero)
  have hK_ne : K_box.Nonempty := ⟨toJoint 0 θStar, (0, θStar),
    ⟨Metric.mem_closedBall_self hM_pd0, Metric.mem_closedBall_self hr_pos.le⟩, rfl⟩
  obtain ⟨zMax, _, hzMax⟩ := hK_cpt.exists_isMaxOn hK_ne hadj_cont.norm.continuousOn
  let M_adj : ℝ := max 0 ‖(fderiv ℝ P.conC zMax).adjoint‖
  refine ⟨Metric.ball θStar r, Metric.ball_mem_nhds θStar hr_pos,
    M_DF + M_adj * M_pd, by positivity, fun θ hθ u hu ↦ ?_⟩
  rw [ParamConicProgram.mem_asmOutputSet_iff] at hu
  obtain ⟨x, lam, hpd, hu_eq⟩ := hu
  have hθ_U₁ : θ ∈ U₁ := hU₁_ball (Metric.ball_subset_ball (min_le_right _ _ |>.trans
    (half_lt_self hδ₀).le) hθ)
  have hp_norm : ‖WithLp.toLp 2 (x, lam)‖ ≤ M_pd := hM_pd θ hθ_U₁ _ hpd
  have hx_norm : ‖x‖ ≤ M_pd :=
    (WithLp.norm_fst_le (x := WithLp.toLp 2 (x, lam))).trans hp_norm
  have hlam_norm : ‖lam‖ ≤ M_pd :=
    (WithLp.norm_snd_le (x := WithLp.toLp 2 (x, lam))).trans hp_norm
  have hz_K : toJoint x θ ∈ K_box :=
    ⟨(x, θ), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm,
      Metric.ball_subset_closedBall hθ⟩, rfl⟩
  obtain ⟨g, hg, w1, hw1, heq⟩ := Set.mem_add.mp hu_eq
  rw [Set.mem_singleton_iff] at hw1
  subst hw1
  have hu_norm : ‖u‖ ≤ ‖toJoint (0 : Eucl n) u‖ := by
    simpa [toJoint_snd] using WithLp.norm_snd_le (x := toJoint (0 : Eucl n) u)
  have hadj_op : ‖(fderiv ℝ P.conC (toJoint x θ)).adjoint‖ ≤ M_adj :=
    (hzMax hz_K).trans (le_max_right _ _)
  have htri : ‖g + (fderiv ℝ P.conC (toJoint x θ)).adjoint lam‖ ≤
      ‖g‖ + ‖(fderiv ℝ P.conC (toJoint x θ)).adjoint lam‖ := norm_add_le _ _
  have hg_le : ‖g‖ ≤ M_DF := hM_DF _ hz_K g hg
  have hl_le : ‖(fderiv ℝ P.conC (toJoint x θ)).adjoint lam‖ ≤ M_adj * M_pd :=
    ((fderiv ℝ P.conC (toJoint x θ)).adjoint.le_opNorm lam).trans
      (mul_le_mul hadj_op hlam_norm (norm_nonneg lam) (le_max_left _ _))
  rw [← heq] at hu_norm
  linarith

/-- Closed-graph regularity of `P.asmOutputSet D_F` under `StandingAssumptions`. -/
theorem hasClosedGraph_asmOutputSet {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    HasClosedGraphMap (P.asmOutputSet D_F) := by
  have hs := standingAssumptions_iff.mp h
  have hF_cons := isPaperConservativeField_iff.mp hs.1
  have hbdd_pd := isLocallyBoundedMap_primalDualSol hF_cons.2.1 hs.2.2.2.1
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
  have hcl_pd := hasClosedGraphMap_iff.mp (hasClosedGraph_primalDualSol
    hF_cons.1.continuous hF_cons.2.1 hF_cons.2.2.1 hF_cons.2.2.2.1
    hs.2.2.2.1 hs.2.2.2.2.2.2.1)
  have hcl_conv := hasClosedGraphMap_iff.mp
    (hF_cons.2.2.1.convexHull hF_cons.2.1 hF_cons.2.2.2.1)
  have hadj_cont : Continuous (fun z : JointSpace n q ↦ (fderiv ℝ P.conC z).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (hs.2.2.2.1.continuous_fderiv one_ne_zero)
  rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
  intro s sLim hs_mem hlim
  rw [Prod.tendsto_iff] at hlim
  obtain ⟨hθ_lim, hu_lim⟩ := hlim
  have hex : ∀ k : ℕ, ∃ (x : Eucl n) (lam : Eucl m),
      WithLp.toLp 2 (x, lam) ∈ P.primalDualSol D_F (s k).1 ∧
      toJoint (0 : Eucl n) (s k).2 ∈
        _root_.convexHull ℝ (D_F (toJoint x (s k).1)) +
          ({(fderiv ℝ P.conC (toJoint x (s k).1)).adjoint lam} : Set (JointSpace n q)) :=
    fun k ↦ (ParamConicProgram.mem_asmOutputSet_iff.mp (hs_mem k))
  choose xSeq lamSeq hpd_seq hu_seq using hex
  obtain ⟨U_pd, hU_pd, M_pd, _, hM_pd⟩ := isLocallyBoundedMap_iff.mp hbdd_pd sLim.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hθ_lim.eventually hU_pd)
  have hp_cb : ∀ k : ℕ, WithLp.toLp 2 (xSeq (k + N), lamSeq (k + N)) ∈
      Metric.closedBall (0 : WithLp 2 (Eucl n × Eucl m)) M_pd := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM_pd _ (hN (k + N) (Nat.le_add_left N k)) _ (hpd_seq (k + N))
  obtain ⟨pBar, _, φ, hφ_mono, hp_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Eucl n × Eucl m)) M_pd).tendsto_subseq hp_cb
  have hθ_sub := hθ_lim.comp (tendsto_add_atTop_nat N |>.comp hφ_mono.tendsto_atTop)
  have hu_sub := hu_lim.comp (tendsto_add_atTop_nat N |>.comp hφ_mono.tendsto_atTop)
  have hpd_bar : pBar ∈ P.primalDualSol D_F sLim.1 :=
    hcl_pd.mem_of_tendsto (hθ_sub.prodMk_nhds hp_lim)
      (Eventually.of_forall fun k ↦ hpd_seq (φ k + N))
  have hx_sub : Tendsto (fun k ↦ xSeq (φ k + N)) atTop (𝓝 pBar.fst) :=
    ((ContinuousLinearMap.fst ℝ (Eucl n) (Eucl m)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl m)).continuous).tendsto _ |>.comp
      hp_lim
  have hlam_sub : Tendsto (fun k ↦ lamSeq (φ k + N)) atTop (𝓝 pBar.snd) :=
    ((ContinuousLinearMap.snd ℝ (Eucl n) (Eucl m)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl m)).continuous).tendsto _ |>.comp
      hp_lim
  have hz_sub : Tendsto (fun k ↦ toJoint (xSeq (φ k + N)) (s (φ k + N)).1) atTop
      (𝓝 (toJoint pBar.fst sLim.1)) :=
    continuous_toJoint.tendsto _ |>.comp (hx_sub.prodMk_nhds hθ_sub)
  have hg_sub : Tendsto (fun k ↦
      toJoint (0 : Eucl n) (s (φ k + N)).2 -
        (fderiv ℝ P.conC (toJoint (xSeq (φ k + N)) (s (φ k + N)).1)).adjoint
          (lamSeq (φ k + N))) atTop
      (𝓝 (toJoint (0 : Eucl n) sLim.2 -
        (fderiv ℝ P.conC (toJoint pBar.fst sLim.1)).adjoint pBar.snd)) :=
    (continuous_toJoint.tendsto _ |>.comp (tendsto_const_nhds.prodMk_nhds hu_sub)).sub
      ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((hadj_cont.tendsto _ |>.comp hz_sub).prodMk_nhds hlam_sub))
  have hg_mem_k : ∀ k : ℕ,
      toJoint (0 : Eucl n) (s (φ k + N)).2 -
        (fderiv ℝ P.conC (toJoint (xSeq (φ k + N)) (s (φ k + N)).1)).adjoint
          (lamSeq (φ k + N)) ∈
      _root_.convexHull ℝ (D_F (toJoint (xSeq (φ k + N)) (s (φ k + N)).1)) := fun k ↦ by
    have hk := hu_seq (φ k + N)
    obtain ⟨g, hg, w1, hw1, heq⟩ := Set.mem_add.mp hk
    rw [Set.mem_singleton_iff] at hw1
    subst hw1
    have : toJoint (0 : Eucl n) (s (φ k + N)).2 -
        (fderiv ℝ P.conC (toJoint (xSeq (φ k + N)) (s (φ k + N)).1)).adjoint
          (lamSeq (φ k + N)) = g := by
      rw [← heq]; abel
    rwa [this]
  have hg_bar : toJoint (0 : Eucl n) sLim.2 -
      (fderiv ℝ P.conC (toJoint pBar.fst sLim.1)).adjoint pBar.snd ∈
      _root_.convexHull ℝ (D_F (toJoint pBar.fst sLim.1)) :=
    hcl_conv.mem_of_tendsto (hz_sub.prodMk_nhds hg_sub) (Eventually.of_forall hg_mem_k)
  change sLim.2 ∈ P.asmOutputSet D_F sLim.1
  rw [ParamConicProgram.mem_asmOutputSet_iff]
  refine ⟨pBar.fst, pBar.snd, hpd_bar, ?_⟩
  exact Set.mem_add.mpr
    ⟨toJoint (0 : Eucl n) sLim.2 -
        (fderiv ℝ P.conC (toJoint pBar.fst sLim.1)).adjoint pBar.snd,
      hg_bar, (fderiv ℝ P.conC (toJoint pBar.fst sLim.1)).adjoint pBar.snd,
      Set.mem_singleton _, sub_add_cancel _ _⟩

end ConicRegularity

end Papers.arxiv_2603_26503
