module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Transverse Screen Rotations, Equipartition of Null Mean Curvature, and Umbilic Obstructions

Section 3.1 (`The Equipartition Condition`) of Menon & Adhikari (`arXiv:2603.14046v1`), proved
under standard Lean axioms, plus genuine 4D Lorentzian counterexamples for Eq. (7) and Theorem 3:
* Transverse rotations (`rotatedS_cov_diag_eq`, `rotatedAlpha_cov_diag_eq`,
  `rotated_equipartition_iff`, `rotated_equipartition_iff_tan_eq`,
  `rotated_equipartition_pi_div_four_of_cross_eq_zero`) and Eq. (7) sign witness
  `errata_rotangle_sign_counterexample` (`Arxiv_macro.tex` lines 319--356).
* Pointwise and smooth local Theorem 3 (`exists_equipartition_angle`, `theorem3_equigen_pointwise`,
  `exists_smooth_equipartition_tetrad`, `theorem3_equigen_smooth_local`) and topological winding
  obstruction `errata_theorem3_umbilic_no_smooth_frame` (`Arxiv_macro.tex` lines 308--357).
-/

public section
open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
namespace Papers.arxiv_2603_14046
local notation "TVec(" I ", " E ", " M ")" => Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
local notation "Euc4" => EuclideanSpace ℝ (Fin 4)
local notation "GMet(" I ", " M ")" => ContMDiffNondegenerateMetric (I := I) (M := M)

section TransverseRotationAndTheorem3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Diagonal covariant derivative along $\hat s = \cos\theta \, s + \sin\theta \, \alpha$. -/
theorem rotatedS_cov_diag_eq (g : GMet(I, M)) (l s α : TVec(I, E, M)) (x : M) (θ : ℝ) :
    g x (g.leviCivitaConnection l x (Real.cos θ • s x + Real.sin θ • α x))
        (Real.cos θ • s x + Real.sin θ • α x) =
      Real.cos θ ^ 2 * g x (g.leviCivitaConnection l x (s x)) (s x) +
        Real.sin θ ^ 2 * g x (g.leviCivitaConnection l x (α x)) (α x) +
        Real.cos θ * Real.sin θ * (g x (g.leviCivitaConnection l x (s x)) (α x) +
          g x (g.leviCivitaConnection l x (α x)) (s x)) :=
  cov_diag_linear_comb g l s α x (Real.cos θ) (Real.sin θ)

/-- Diagonal covariant derivative along $\hat\alpha = -\sin\theta \, s + \cos\theta \, \alpha$. -/
theorem rotatedAlpha_cov_diag_eq (g : GMet(I, M)) (l s α : TVec(I, E, M)) (x : M) (θ : ℝ) :
    g x (g.leviCivitaConnection l x ((-Real.sin θ) • s x + Real.cos θ • α x))
        ((-Real.sin θ) • s x + Real.cos θ • α x) =
      Real.cos θ ^ 2 * g x (g.leviCivitaConnection l x (α x)) (α x) +
        Real.sin θ ^ 2 * g x (g.leviCivitaConnection l x (s x)) (s x) -
        Real.cos θ * Real.sin θ * (g x (g.leviCivitaConnection l x (s x)) (α x) +
          g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  rw [cov_diag_linear_comb g l s α x (-Real.sin θ) (Real.cos θ)]; ring

/-- Exact trigonometric equipartition condition for any screen rotation angle $\theta$. -/
theorem rotated_equipartition_iff (g : GMet(I, M)) (l s α : TVec(I, E, M)) (x : M) (θ : ℝ) :
    g x (g.leviCivitaConnection l x (Real.cos θ • s x + Real.sin θ • α x))
        (Real.cos θ • s x + Real.sin θ • α x) =
      g x (g.leviCivitaConnection l x ((-Real.sin θ) • s x + Real.cos θ • α x))
        ((-Real.sin θ) • s x + Real.cos θ • α x) ↔
      Real.cos (2 * θ) * (g x (g.leviCivitaConnection l x (s x)) (s x) -
        g x (g.leviCivitaConnection l x (α x)) (α x)) +
      Real.sin (2 * θ) * (g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x)) = 0 := by
  rw [← sub_eq_zero, rotated_cov_diag_diff_eq]

/-- Tangent form of equipartition when $B = g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) \ne 0$. -/
theorem rotated_equipartition_iff_tan_eq (g : GMet(I, M)) (l s α : TVec(I, E, M)) (x : M) (θ : ℝ)
    (hB : g x (g.leviCivitaConnection l x (s x)) (α x) +
      g x (g.leviCivitaConnection l x (α x)) (s x) ≠ 0) :
    (g x (g.leviCivitaConnection l x (Real.cos θ • s x + Real.sin θ • α x))
        (Real.cos θ • s x + Real.sin θ • α x) =
      g x (g.leviCivitaConnection l x ((-Real.sin θ) • s x + Real.cos θ • α x))
        ((-Real.sin θ) • s x + Real.cos θ • α x)) ↔
      Real.cos (2 * θ) ≠ 0 ∧ Real.tan (2 * θ) = -(g x (g.leviCivitaConnection l x (s x)) (s x) -
        g x (g.leviCivitaConnection l x (α x)) (α x)) /
        (g x (g.leviCivitaConnection l x (s x)) (α x) +
          g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  rw [rotated_equipartition_iff]; refine ⟨fun heq ↦ ?_, fun ⟨hcos, htan⟩ ↦ ?_⟩
  · have hcos : Real.cos (2 * θ) ≠ 0 := fun hc ↦ by
      have h1 := Real.cos_sq_add_sin_sq (2 * θ); rw [hc, sq, zero_mul, zero_add] at h1
      rw [hc, zero_mul, zero_add] at heq
      exact (mul_eq_zero.mp heq).elim (fun hs ↦ by simp [hs] at h1) hB
    refine ⟨hcos, ?_⟩; rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos]; field_simp [hB]; linarith
  · rw [Real.tan_eq_sin_div_cos] at htan; rw [(div_eq_iff hcos).mp htan]; field_simp [hB]; ring

/-- When $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$, $\theta = \pi / 4$ gives
equipartition of null mean curvature. -/
theorem rotated_equipartition_pi_div_four_of_cross_eq_zero (g : GMet(I, M))
    (l s α : TVec(I, E, M)) (x : M) (hB0 : g x (g.leviCivitaConnection l x (s x)) (α x) +
      g x (g.leviCivitaConnection l x (α x)) (s x) = 0) :
    g x (g.leviCivitaConnection l x (Real.cos (Real.pi / 4) • s x + Real.sin (Real.pi / 4) • α x))
        (Real.cos (Real.pi / 4) • s x + Real.sin (Real.pi / 4) • α x) =
      g x (g.leviCivitaConnection l x
          ((-Real.sin (Real.pi / 4)) • s x + Real.cos (Real.pi / 4) • α x))
        ((-Real.sin (Real.pi / 4)) • s x + Real.cos (Real.pi / 4) • α x) := by
  rw [rotated_equipartition_iff, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, hB0, zero_mul, mul_zero, add_zero]

/-- For any smooth null tetrad `(s, l, α, n)`, there exists `Θ : M → ℝ` such that the rotated
frame satisfies all null-tetrad inner products and equipartition at every point of `M`. -/
theorem exists_equipartition_angle (g : GMet(I, M)) {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) :
    ∃ Θ : M → ℝ, (∀ x : M, let sh := rotatedSFun s α Θ x; let ah := rotatedAlphaFun s α Θ x
        g x sh sh = 1 ∧ g x ah ah = 1 ∧ g x (n x) (l x) = -1 ∧ g x (l x) (l x) = 0 ∧
          g x (n x) (n x) = 0 ∧ g x sh (l x) = 0 ∧ g x sh ah = 0 ∧ g x sh (n x) = 0 ∧
          g x (l x) ah = 0 ∧ g x ah (n x) = 0) ∧
      ∀ x : M, g x (g.leviCivitaConnection l x (rotatedSFun s α Θ x)) (rotatedSFun s α Θ x) -
        g x (g.leviCivitaConnection l x (rotatedAlphaFun s α Θ x)) (rotatedAlphaFun s α Θ x) =
        0 := by
  let A (x) := g x (g.leviCivitaConnection l x (s x)) (s x) -
    g x (g.leviCivitaConnection l x (α x)) (α x)
  let B (x) := g x (g.leviCivitaConnection l x (s x)) (α x) +
    g x (g.leviCivitaConnection l x (α x)) (s x)
  let Θ (x) := if B x = 0 then Real.pi / 4 else (1 / 2 : ℝ) * Real.arctan (-A x / B x)
  refine ⟨Θ, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [rotatedSFun_apply, rotatedAlphaFun_apply] using isNullTetradAt_orthoRotation g
      (s x) (l x) (α x) (n x) ((isNullTetrad_iff g s l α n).mp htet x) (Real.cos_sq_add_sin_sq _)
  · rw [sub_eq_zero, rotatedSFun_apply, rotatedAlphaFun_apply, rotated_equipartition_iff]
    change Real.cos (2 * Θ x) * A x + Real.sin (2 * Θ x) * B x = 0; dsimp only [Θ]
    split_ifs with hBx
    · rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, hBx]; ring
    · rw [show 2 * ((1 / 2 : ℝ) * Real.arctan (-A x / B x)) = Real.arctan (-A x / B x) by ring,
        Real.cos_arctan, Real.sin_arctan]; field_simp [hBx]; ring

/-- Pointwise local existence of orthonormal screen vectors admitting equipartition near `x₀`. -/
theorem theorem3_equigen_pointwise (g : GMet(I, M)) (hg : IsLorentzianMetric 3 g)
    (h4 : Module.finrank ℝ E = 4) (l : TVec(I, E, M)) (hgeod : IsNullGeodesicField g l) (x₀ : M) :
    ∃ (U : Opens M) (_ : x₀ ∈ U) (sh ah : Π x : U, TangentSpace I x), ∀ x : U,
      let gU := g.restrictOpenTangentSpace U; let lU := restrictSection U l
      gU x (sh x) (sh x) = 1 ∧ gU x (ah x) (ah x) = 1 ∧ gU x (sh x) (ah x) = 0 ∧
        gU x (sh x) (lU x) = 0 ∧ gU x (ah x) (lU x) = 0 ∧
        gU x (gU.leviCivitaConnection lU x (sh x)) (sh x) -
          gU x (gU.leviCivitaConnection lU x (ah x)) (ah x) = 0 := by
  obtain ⟨U, hx₀U, s, α, n, htet⟩ :=
    exists_nullTetrad_near_of_isNullGeodesicField g hg h4 l hgeod x₀
  obtain ⟨Θ, horth, heq⟩ := exists_equipartition_angle (g.restrictOpenTangentSpace U) htet
  refine ⟨U, hx₀U, rotatedSFun s α Θ, rotatedAlphaFun s α Θ, fun x ↦ ?_⟩
  obtain ⟨hss, hαα, _, _, _, hsl, hsα, _, hlα, _⟩ := horth x
  exact ⟨hss, hαα, hsα, hsl, ((g.restrictOpenTangentSpace U).apply_comm x _ _).trans hlα, heq x⟩

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_symm_openEquiv {U : Opens M} {x₀ : U} (w : Π y : U, TangentSpace I y.1)
    (hw : ContMDiffAt I I.tangent ∞ (fun y : U ↦ TotalSpace.mk' E (y : M) (w y)) x₀) :
    ContMDiffAt I I.tangent ∞
      (T% (fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (w y))) x₀ := by
  rw [contMDiffAt_section_iff]; let eU := trivializationAt E (TangentSpace I : U → Type _) x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_totalSpace_iff.mp hw).2 ?_
  filter_upwards [eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀),
    continuousAt_subtype_val.eventually
      (eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ _)),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hyU hyM hsymm
  set z : E := (eM ⟨y.1, w y⟩).2; have hmem : (⟨y.1, w y⟩ : TangentBundle I M) ∈ eM.source := hyM
  have hMz : eM.symmL ℝ y.1 z = w y := (eM.continuousLinearEquivAt ℝ y.1 hyM).injective <|
    congrArg Prod.snd (by rw [eM.symmL_apply hyM, eM.apply_mk_symm hyM]
                          exact Prod.ext (eM.coe_fst hmem).symm rfl)
  have hUz : (tangentSpaceOpenEquiv (I := I) y).symm (w y) = eU.symmL ℝ y z :=
    (tangentSpaceOpenEquiv (I := I) y).injective
      (by rw [ContinuousLinearEquiv.apply_symm_apply, hsymm z, hMz])
  rw [hUz, eU.symmL_apply hyU, eU.apply_mk_symm hyU]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_tangentSpaceOpenEquiv_lift {U : Opens M} (Z : TVec(I, E, U)) :
    ContMDiff I I.tangent ∞
      (fun y : U ↦ TotalSpace.mk' E (y : M) (tangentSpaceOpenEquiv (I := I) y (Z y))) :=
  (((contMDiff_subtype_val (I := I) (U := U)).contMDiff_tangentMap le_rfl).comp Z.contMDiff).congr
    fun y ↦ (tangentMap_subtype_val ⟨y, Z y⟩).symm

private theorem g_restrict_cov_apply (g : GMet(I, M)) (U : Opens M) (l : TVec(I, E, M))
    (z : U) (w₁ w₂ : TangentSpace I z) :
    (g.restrictOpenTangentSpace U) z
        ((g.restrictOpenTangentSpace U).leviCivitaConnection (restrictSection U l) z w₁) w₂ =
      g z.1 (g.leviCivitaConnection l z.1 (tangentSpaceOpenEquiv (I := I) z w₁))
        (tangentSpaceOpenEquiv (I := I) z w₂) := by
  rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    show (restrictSection U l : Π y : U, TangentSpace I y) =
      VectorField.mpullback I I Subtype.val l from funext (restrictSection_eq_mpullback U l),
    ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
      g (U := U) (g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection
      ((l.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) w₁]

/-- Smooth local existence of an equipartition rotation on a null tetrad where the Sachs shear is
either nonzero at `x₀` or vanishes on a neighborhood of `x₀`. -/
theorem exists_smooth_equipartition_tetrad (g : GMet(I, M)) {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (x₀ : M)
    (hshear : (∃ u v : TangentSpace I x₀, nullShearTensor g l s α x₀ u v ≠ 0) ∨
      ∀ᶠ y in 𝓝 x₀, ∀ u v : TangentSpace I y, nullShearTensor g l s α y u v = 0) :
    ∃ (W : Opens M) (_ : x₀ ∈ W) (sh ah : TVec(I, E, W)),
      IsNullTetrad (g.restrictOpenTangentSpace W) sh (restrictSection W l) ah
          (restrictSection W n) ∧
        AdmitsEquipartition (g.restrictOpenTangentSpace W) (restrictSection W l) sh ah := by
  let A (y) := g y (g.leviCivitaConnection l y (s y)) (s y) -
    g y (g.leviCivitaConnection l y (α y)) (α y)
  let B (y) := g y (g.leviCivitaConnection l y (s y)) (α y) +
    g y (g.leviCivitaConnection l y (α y)) (s y)
  have hA_sm := (contMDiff_g_leviCivita_pair g l s s).sub (contMDiff_g_leviCivita_pair g l α α)
  have hB_sm := (contMDiff_g_leviCivita_pair g l s α).add (contMDiff_g_leviCivita_pair g l α s)
  have htri : A x₀ ≠ 0 ∨ B x₀ ≠ 0 ∨ ∀ᶠ y in 𝓝 x₀, A y = 0 ∧ B y = 0 := by
    rcases hshear with ⟨u, v, huv⟩ | hzero
    · by_contra h; push Not at h
      have hexp := nullShearTensor_eq_tetrad g l s α x₀ u v
      have hA0 : A x₀ = 0 := h.1; have hB0 : B x₀ = 0 := h.2.1; dsimp only [A, B] at hA0 hB0
      rw [hA0, zero_mul, zero_add, add_comm (g x₀ (g.leviCivitaConnection l x₀ (α x₀)) (s x₀)),
        hB0, zero_mul] at hexp; exact huv (by linarith)
    · right; right; filter_upwards [hzero] with y hy
      obtain ⟨hss, hαα, _, _, _, _, hsα, _, _, _⟩ := (isNullTetrad_iff g s l α n).mp htet y
      have h1 := nullShearTensor_eq_tetrad g l s α y (s y) (s y)
      have h2 := nullShearTensor_eq_tetrad g l s α y (s y) (α y)
      simp only [hy, mul_zero, hss, hαα, hsα, (g.apply_comm y (α y) (s y)).trans hsα] at h1 h2
      exact ⟨by dsimp only [A]; linarith, by dsimp only [B]; linarith⟩
  have hex : ∃ (W : Opens M) (_ : x₀ ∈ W) (Θ : W → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ ∧
      ∀ y : W, Real.cos (2 * Θ y) * A y.1 + Real.sin (2 * Θ y) * B y.1 = 0 := by
    rcases htri with hAx₀ | hBx₀ | hzero
    · refine ⟨⟨{y | A y ≠ 0}, isOpen_ne.preimage hA_sm.continuous⟩, hAx₀,
        fun y ↦ Real.pi / 4 + (1 / 2 : ℝ) * Real.arctan (B y.1 / A y.1), contMDiff_const.add <|
        contMDiff_const.mul <| (Real.contDiff_arctan (n := ∞)).contMDiff.comp <|
        (hB_sm.comp contMDiff_subtype_val).div₀ (hA_sm.comp contMDiff_subtype_val) fun y ↦ y.2,
        fun y ↦ ?_⟩
      rw [show 2 * (Real.pi / 4 + (1 / 2 : ℝ) * Real.arctan (B y.1 / A y.1)) =
        Real.arctan (B y.1 / A y.1) + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, Real.sin_arctan, Real.cos_arctan]
      have hyA : A y.1 ≠ 0 := y.2; field_simp [hyA]; ring
    · refine ⟨⟨{y | B y ≠ 0}, isOpen_ne.preimage hB_sm.continuous⟩, hBx₀,
        fun y ↦ (1 / 2 : ℝ) * Real.arctan (-A y.1 / B y.1), contMDiff_const.mul <|
        (Real.contDiff_arctan (n := ∞)).contMDiff.comp <|
        (hA_sm.comp contMDiff_subtype_val).neg.div₀ (hB_sm.comp contMDiff_subtype_val) fun y ↦ y.2,
        fun y ↦ ?_⟩
      rw [show 2 * ((1 / 2 : ℝ) * Real.arctan (-A y.1 / B y.1)) = Real.arctan (-A y.1 / B y.1)
        by ring, Real.cos_arctan, Real.sin_arctan]; have hyB : B y.1 ≠ 0 := y.2
      field_simp [hyB]; ring
    · obtain ⟨V, hV, hVo, hx₀V⟩ := eventually_nhds_iff.mp hzero
      exact ⟨⟨V, hVo⟩, hx₀V, fun _ ↦ 0, contMDiff_const, fun y ↦ by
        rw [(hV y.1 y.2).1, (hV y.1 y.2).2, mul_zero, mul_zero, add_zero]⟩
  obtain ⟨W, hx₀W, Θ, hΘ, hΘeq⟩ := hex
  refine ⟨W, hx₀W, rotatedS (restrictSection W s) (restrictSection W α) Θ hΘ,
    rotatedAlpha (restrictSection W s) (restrictSection W α) Θ hΘ,
    isNullTetrad_rotatedFrame (g.restrictOpenTangentSpace W) (isNullTetrad_restrict g W htet) Θ hΘ,
    (admitsEquipartition_iff _ _ _ _).mpr fun y ↦ ?_⟩
  simpa only [rotatedS_apply, rotatedAlpha_apply, rotated_equipartition_iff,
    g_restrictOpenTangentSpace_leviCivita] using hΘeq y

/-- Smooth local existence of orthonormal screen vector fields `(sh, ah)` admitting equipartition
around any non-umbilic or locally shear-free point `x₀` of a 4D Lorentzian manifold. -/
theorem theorem3_equigen_smooth_local (g : GMet(I, M)) (hg : IsLorentzianMetric 3 g)
    (h4 : Module.finrank ℝ E = 4) (l : TVec(I, E, M)) (hgeod : IsNullGeodesicField g l) (x₀ : M)
    (hreg : (∃ u v : TangentSpace I x₀, g x₀ u (l x₀) = 0 ∧ g x₀ v (l x₀) = 0 ∧
        g x₀ u u = 1 ∧ g x₀ v v = 1 ∧ g x₀ u v = 0 ∧
        g x₀ (g.leviCivitaConnection l x₀ u) u ≠ g x₀ (g.leviCivitaConnection l x₀ v) v) ∨
      ∀ᶠ y in 𝓝 x₀, ∀ u v : TangentSpace I y, g y u (l y) = 0 → g y v (l y) = 0 →
        g y u u = 1 → g y v v = 1 → g y u v = 0 →
        g y (g.leviCivitaConnection l y u) u = g y (g.leviCivitaConnection l y v) v) :
    ∃ (W : Opens M) (_ : x₀ ∈ W) (sh ah nW : TVec(I, E, W)),
      IsNullTetrad (g.restrictOpenTangentSpace W) sh (restrictSection W l) ah nW ∧
        AdmitsEquipartition (g.restrictOpenTangentSpace W) (restrictSection W l) sh ah := by
  obtain ⟨U, hx₀U, s, α, n, htet⟩ :=
    exists_nullTetrad_near_of_isNullGeodesicField g hg h4 l hgeod x₀
  let gU := g.restrictOpenTangentSpace U; let lU := restrictSection U l; let p₀ : U := ⟨x₀, hx₀U⟩
  have hgeodU := (isNullGeodesicField_iff gU lU).mp (isNullGeodesicField_restrict g U hgeod)
  have hcov_pull := g_restrict_cov_apply (I := I) g U l
  have hshearU : (∃ u v : TangentSpace I p₀, nullShearTensor gU lU s α p₀ u v ≠ 0) ∨
      ∀ᶠ y in 𝓝 p₀, ∀ u v : TangentSpace I y, nullShearTensor gU lU s α y u v = 0 := by
    rcases hreg with ⟨u, v, hul, hvl, huu, hvv, _, hneq⟩ | hzero
    · left; by_contra h0; push Not at h0
      obtain ⟨hss, hαα, _, hll, _, hsl, hsα, _, hlα, _⟩ := (isNullTetrad_iff gU s lU α n).mp htet p₀
      have h1 := nullShearTensor_eq_tetrad gU lU s α p₀ (s p₀) (s p₀)
      have h2 := nullShearTensor_eq_tetrad gU lU s α p₀ (s p₀) (α p₀)
      simp only [h0, mul_zero, hss, hαα, hsα, (gU.apply_comm p₀ (α p₀) (s p₀)).trans hsα] at h1 h2
      have hdiag : gU p₀ (gU.leviCivitaConnection lU p₀ (s p₀)) (s p₀) =
          gU p₀ (gU.leviCivitaConnection lU p₀ (α p₀)) (α p₀) := by linarith
      have hcross : gU p₀ (gU.leviCivitaConnection lU p₀ (s p₀)) (α p₀) +
          gU p₀ (gU.leviCivitaConnection lU p₀ (α p₀)) (s p₀) = 0 := by linarith
      let eqv := tangentSpaceOpenEquiv (I := I) p₀
      have heval (w : TangentSpace I x₀) (hwl : g x₀ w (l x₀) = 0) (hww : g x₀ w w = 1) :
          g x₀ (g.leviCivitaConnection l x₀ w) w =
            gU p₀ (gU.leviCivitaConnection lU p₀ (s p₀)) (s p₀) := by
        let w' := eqv.symm w
        have hw'l : gU p₀ w' (lU p₀) = 0 := by
          rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
            tangentSpaceOpenEquiv_restrictSection]
          change g p₀.1 (eqv w') (l p₀.1) = 0
          rw [show eqv w' = w from eqv.apply_symm_apply w]; exact hwl
        have hw'w : gU p₀ w' w' = 1 := by
          rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
          change g p₀.1 (eqv w') (eqv w') = 1
          rw [show eqv w' = w from eqv.apply_symm_apply w]; exact hww
        have hexp := tetrad_expand gU h4 htet p₀ w'; rw [hw'l, zero_smul, sub_zero] at hexp
        change w' = gU p₀ w' (s p₀) • s p₀ - gU p₀ w' (n p₀) • lU p₀ + gU p₀ w' (α p₀) • α p₀
          at hexp
        have hnorm : gU p₀ w' (s p₀) ^ 2 + gU p₀ w' (α p₀) ^ 2 = 1 := by
          refine (?_ : gU p₀ w' w' = _).symm.trans hw'w; conv_lhs => rw [hexp]
          simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
            hss, hsα, (gU.apply_comm p₀ (α p₀) (s p₀)).trans hsα, hαα, hsl,
            (gU.apply_comm p₀ (lU p₀) (s p₀)).trans hsl, hlα,
            (gU.apply_comm p₀ (α p₀) (lU p₀)).trans hlα, hll]; ring
        have hll_all (y) := ((isNullTetrad_iff gU s lU α n).mp htet y).2.2.2.1
        rw [show g x₀ (g.leviCivitaConnection l x₀ w) w = gU p₀ (gU.leviCivitaConnection lU p₀ w')
          w' by rw [hcov_pull p₀ w' w', eqv.apply_symm_apply]]
        conv_lhs => rw [hexp]
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
          (hgeodU p₀).2.2, map_zero, zero_apply, mul_zero, sub_zero, add_zero,
          g_leviCivita_self_eq_zero_of_const gU lU hll_all p₀ (s p₀),
          g_leviCivita_self_eq_zero_of_const gU lU hll_all p₀ (α p₀), ← hdiag]
        linear_combination (gU p₀ (gU.leviCivitaConnection lU p₀ (s p₀)) (s p₀)) * hnorm +
          (gU p₀ w' (s p₀) * gU p₀ w' (α p₀)) * hcross
      exact hneq ((heval u hul huu).trans (heval v hvl hvv).symm)
    · right; filter_upwards [continuousAt_subtype_val.eventually hzero] with y hy u v
      obtain ⟨hss, hαα, _, _, _, hsl, hsα, _, hlα, _⟩ := (isNullTetrad_iff gU s lU α n).mp htet y
      let eqv := tangentSpaceOpenEquiv (I := I) y
      have hαl := (gU.apply_comm y (α y) (lU y)).trans hlα
      have hyU (w₁ w₂) (h1 : gU y w₁ (lU y) = 0) (h2 : gU y w₂ (lU y) = 0) (h3 : gU y w₁ w₁ = 1)
          (h4 : gU y w₂ w₂ = 1) (h5 : gU y w₁ w₂ = 0) :
          gU y (gU.leviCivitaConnection lU y w₁) w₁ =
            gU y (gU.leviCivitaConnection lU y w₂) w₂ := by
        rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply] at h1 h2 h3 h4 h5
        rw [tangentSpaceOpenEquiv_restrictSection, hcov_pull, hcov_pull] at *
        exact hy (eqv w₁) (eqv w₂) h1 h2 h3 h4 h5
      have hg_comb (a b d e : ℝ) :
          gU y (a • s y + b • α y) (d • s y + e • α y) = a * d + b * e := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, hαα, hsα,
          (gU.apply_comm y (α y) (s y)).trans hsα]; ring
      have hgl_comb (a b : ℝ) : gU y (a • s y + b • α y) (lU y) = 0 := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsl, hαl, mul_zero,
          add_zero]
      let c : ℝ := 1 / Real.sqrt 2
      have hc2 : c ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hpq_eq := hyU (c • s y + c • α y) (c • s y + (-c) • α y) (hgl_comb c c) (hgl_comb c (-c))
        (by rw [hg_comb]; linear_combination 2 * hc2)
        (by rw [hg_comb]; linear_combination 2 * hc2) (by rw [hg_comb]; ring)
      have hcross : gU y (gU.leviCivitaConnection lU y (α y)) (s y) +
          gU y (gU.leviCivitaConnection lU y (s y)) (α y) = 0 := by
        rw [cov_diag_linear_comb gU lU s α y, cov_diag_linear_comb gU lU s α y] at hpq_eq
        nlinarith [hc2, hpq_eq]
      have hexp := nullShearTensor_eq_tetrad gU lU s α y u v
      rw [hyU (s y) (α y) hsl hαl hss hαα hsα, sub_self, zero_mul, zero_add, hcross,
        zero_mul] at hexp; linarith
  obtain ⟨V, hp₀V, shV, ahV, htetV, heqV⟩ := exists_smooth_equipartition_tetrad gU htet p₀ hshearU
  let W : Opens M := ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtype_val V V.isOpen⟩
  let toV : W → V := fun z ↦ ⟨⟨z.1, Subtype.coe_image_subset _ _ z.2⟩,
    let ⟨a, ha, h⟩ := z.2; (Subtype.ext h : a = ⟨z.1, _⟩) ▸ ha⟩
  have htoV_sm : ContMDiff I I ∞ toV := by
    rw [← ContMDiff.subtypeVal_comp_iff, ← ContMDiff.subtypeVal_comp_iff]
    exact contMDiff_subtype_val
  let liftW (Z : TVec(I, E, V)) : TVec(I, E, W) :=
    ⟨fun z ↦ (tangentSpaceOpenEquiv (I := I) z).symm (tangentSpaceOpenEquiv (I := I)
        ((toV z : V) : U) (tangentSpaceOpenEquiv (I := I) (toV z) (Z (toV z)))),
      fun z₀ ↦ contMDiffAt_symm_openEquiv _ <|
        ((((contMDiff_subtype_val (I := I) (U := U)).contMDiff_tangentMap le_rfl).comp
          (contMDiff_tangentSpaceOpenEquiv_lift Z) |>.congr fun q ↦
            (tangentMap_subtype_val ⟨q.1, _⟩).symm) (toV z₀)).comp z₀ htoV_sm.contMDiffAt⟩
  have hlift_apply (Z : TVec(I, E, V)) (z : W) : tangentSpaceOpenEquiv (I := I) z (liftW Z z) =
      tangentSpaceOpenEquiv (I := I) ((toV z : V) : U)
        (tangentSpaceOpenEquiv (I := I) (toV z) (Z (toV z))) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  refine ⟨W, ⟨p₀, hp₀V, rfl⟩, liftW shV, liftW ahV, liftW (restrictSection V n),
    (isNullTetrad_iff _ _ _ _ _).mpr fun z ↦ ?_, (admitsEquipartition_iff _ _ _ _).mpr fun z ↦ ?_⟩
  · simpa only [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, hlift_apply,
      tangentSpaceOpenEquiv_restrictSection, gU, lU] using
      (isNullTetrad_iff _ _ _ _ _).mp htetV (toV z)
  · have hcovW (X : TVec(I, E, V)) : (g.restrictOpenTangentSpace W) z
        ((g.restrictOpenTangentSpace W).leviCivitaConnection (restrictSection W l) z (liftW X z))
        (liftW X z) = (gU.restrictOpenTangentSpace V) (toV z)
        ((gU.restrictOpenTangentSpace V).leviCivitaConnection (restrictSection V lU) (toV z)
          (X (toV z))) (X (toV z)) := by
      rw [g_restrict_cov_apply (I := I) g W l z, g_restrict_cov_apply (I := I) gU V lU (toV z),
        hcov_pull ((toV z : V) : U), hlift_apply]
    rw [hcovW shV, hcovW ahV]; exact (admitsEquipartition_iff _ _ _ _).mp heqV (toV z)

end TransverseRotationAndTheorem3

section UmbilicErrataCounterexamples

/-- Open domain $U_{\mathrm{umb}} = \{p \in \mathbb{R}^4 \mid (p_1 p_2)^2 + (p_1 p_3)^2 < 1/4\}$. -/
def umbilicDomain : Opens Euc4 := ⟨{p : Euc4 | (p 1 * p 2) ^ 2 + (p 1 * p 3) ^ 2 < 1 / 4},
  isOpen_lt (((((EuclideanSpace.proj 1).continuous.mul (EuclideanSpace.proj 2).continuous).pow
    2).add (((EuclideanSpace.proj 1).continuous.mul (EuclideanSpace.proj 3).continuous).pow 2)))
    continuous_const⟩

/-- Origin $0 \in U_{\mathrm{umb}}$. -/
def umbilicOrigin : umbilicDomain :=
  ⟨0, by change ((0 : ℝ) * 0) ^ 2 + (0 * 0) ^ 2 < 1 / 4; norm_num⟩

/-- Coordinate matrix of $g = -2 \, dx^0 dx^1 + (1 + x^1 x^2)(dx^2)^2 +
2 x^1 x^3 \, dx^2 dx^3 + (1 - x^1 x^2)(dx^3)^2$. -/
def umbilicMat (p : Euc4) : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else if i = 2 ∧ j = 2 then 1 + p 1 * p 2
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then p 1 * p 3
  else if i = 3 ∧ j = 3 then 1 - p 1 * p 2 else 0

private theorem umbilicMat_contDiff (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Euc4 ↦ umbilicMat p i j) umbilicDomain := by
  have hp (k : Fin 4) := (EuclideanSpace.proj k : Euc4 →L[ℝ] ℝ).contDiff (n := ∞)
  refine ContDiff.contDiffOn ?_; dsimp only [umbilicMat]; split_ifs
  all_goals first | exact contDiff_const | exact contDiff_const.add ((hp 1).mul (hp 2)) |
    exact contDiff_const.sub ((hp 1).mul (hp 2)) | exact (hp 1).mul (hp 3)

private theorem umbilicMat_isSymm (p : Euc4) : (umbilicMat p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [umbilicMat]

private theorem umbilicMat_det_ne_zero (p : Euc4) (hp : p ∈ umbilicDomain) :
    (umbilicMat p).det ≠ 0 := by
  have hdet : (umbilicMat p).det = -(1 - (p 1 * p 2) ^ 2 - (p 1 * p 3) ^ 2) := by
    rw [Matrix.det_fin_four]; simp [umbilicMat]; ring
  rw [hdet]; change (p 1 * p 2) ^ 2 + (p 1 * p 3) ^ 2 < 1 / 4 at hp; linarith

/-- Smooth Lorentzian metric on `umbilicDomain` built via `Lorentzian.mkCoordMetric`. -/
def umbilicMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Euc4)) (M := umbilicDomain) :=
  mkCoordMetric umbilicDomain umbilicMat umbilicMat_contDiff
    (fun p _ ↦ umbilicMat_isSymm p) umbilicMat_det_ne_zero

/-- Smooth coordinate null vector field $l = \partial / \partial x^1$ on `umbilicDomain`. -/
def umbilicL : TVec(𝓘(ℝ, Euc4), Euc4, umbilicDomain) := coordVec umbilicDomain 1

private theorem umbilicMetric_apply_eq (q : umbilicDomain) (v w : TangentSpace 𝓘(ℝ, Euc4) q) :
    umbilicMetric q v w =
      -(tangentCoordEquiv umbilicDomain q v 0 * tangentCoordEquiv umbilicDomain q w 1 +
          tangentCoordEquiv umbilicDomain q v 1 * tangentCoordEquiv umbilicDomain q w 0) +
        (1 + q.1 1 * q.1 2) * tangentCoordEquiv umbilicDomain q v 2 *
          tangentCoordEquiv umbilicDomain q w 2 +
        q.1 1 * q.1 3 * (tangentCoordEquiv umbilicDomain q v 2 *
          tangentCoordEquiv umbilicDomain q w 3 +
          tangentCoordEquiv umbilicDomain q v 3 * tangentCoordEquiv umbilicDomain q w 2) +
        (1 - q.1 1 * q.1 2) * tangentCoordEquiv umbilicDomain q v 3 *
          tangentCoordEquiv umbilicDomain q w 3 := by
  change mkCoordMetric umbilicDomain umbilicMat umbilicMat_contDiff
    (fun p _ ↦ umbilicMat_isSymm p) umbilicMat_det_ne_zero q v w = _
  rw [mkCoordMetric_apply]; simp [Fin.sum_univ_four, umbilicMat]; ring

/-- `umbilicMetric` is a genuine 4D Lorentzian metric of signature `(3, 1)` on `umbilicDomain`. -/
theorem isLorentzianMetric_umbilicMetric : IsLorentzianMetric 3 umbilicMetric := by
  have hstar : StarConvex ℝ (0 : Euc4) (umbilicDomain : Set Euc4) := fun p hp a b _ hb0 hab ↦ by
    change ((a • (0 : Euc4) + b • p) 1 * (a • (0 : Euc4) + b • p) 2) ^ 2 +
      ((a • (0 : Euc4) + b • p) 1 * (a • (0 : Euc4) + b • p) 3) ^ 2 < 1 / 4
    change (p 1 * p 2) ^ 2 + (p 1 * p 3) ^ 2 < 1 / 4 at hp
    simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul]
    calc (b * p 1 * (b * p 2)) ^ 2 + (b * p 1 * (b * p 3)) ^ 2
        = b ^ 4 * ((p 1 * p 2) ^ 2 + (p 1 * p 3) ^ 2) := by ring
      _ ≤ 1 * ((p 1 * p 2) ^ 2 + (p 1 * p 3) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 (by linarith)) (by positivity)
      _ < 1 / 4 := by linarith
  let _ : PreconnectedSpace umbilicDomain :=
    Subtype.preconnectedSpace (hstar.isPathConnected umbilicOrigin.2).isConnected.isPreconnected
  refine isLorentzianMetric_of_signature_eq (x₀ := umbilicOrigin) ?_
  let B := (umbilicMetric umbilicOrigin).toBilinForm
  let eqv := tangentCoordEquiv umbilicDomain umbilicOrigin
  let vPos : Fin 3 → _ := ![eqv.symm (WithLp.toLp 2 ![1, -1, 0, 0]),
    eqv.symm (WithLp.toLp 2 ![0, 0, 1, 0]), eqv.symm (WithLp.toLp 2 ![0, 0, 0, 1])]
  let vNeg : Fin 1 → _ := ![eqv.symm (WithLp.toLp 2 ![1, 1, 0, 0])]
  have hB (u w) : B u w = -(eqv u 0 * eqv w 1 + eqv u 1 * eqv w 0) +
      eqv u 2 * eqv w 2 + eqv u 3 * eqv w 3 := by
    change umbilicMetric umbilicOrigin u w = _
    rw [umbilicMetric_apply_eq, show umbilicOrigin.1 = 0 from rfl]; simp [eqv]
  have hle3 : 3 ≤ sigPos B.toQuadraticMap := by
    simpa using B.card_le_sigPos_toQuadraticMap_of_iIsOrtho (v := vPos)
      (fun i j hij ↦ by
        change B (vPos i) (vPos j) = 0; rw [hB]
        fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | simp [vPos, eqv.apply_symm_apply])
      (fun i ↦ by rw [hB]; fin_cases i <;> simp [vPos, eqv.apply_symm_apply])
  have hle1 : 1 ≤ sigNeg B.toQuadraticMap := by
    simpa using B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (v := vNeg)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (fun i ↦ by rw [hB]; fin_cases i; simp [vNeg, eqv.apply_symm_apply])
  have hndQ : B.toQuadraticMap.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr <|
    (Submodule.eq_bot_iff _).mpr fun v hv ↦
      (umbilicMetric.nondegenerate umbilicOrigin).1 v fun w ↦ by
        have hw : B.toQuadraticMap.polarBilin v w = 0 := by rw [hv.2]; rfl
        rw [QuadraticMap.polarBilin_apply_apply] at hw
        simp only [QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
          LinearMap.add_apply] at hw
        have hsym : B w v = B v w := umbilicMetric.apply_comm umbilicOrigin w v; linarith
  have hsum : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = 4 := by
    rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hndQ,
      TauCeti.finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin]
  exact Prod.ext (by rw [umbilicMetric.signature_fst]; change sigPos B.toQuadraticMap = 3; omega)
    (by rw [umbilicMetric.signature_snd]; change sigNeg B.toQuadraticMap = 1; omega)

/-- `umbilicL = ∂/∂x¹` is a smooth affinely parameterized null geodesic congruence on
`(umbilicDomain, umbilicMetric)`. -/
theorem isNullGeodesicField_umbilicL : IsNullGeodesicField umbilicMetric umbilicL := by
  rw [isNullGeodesicField_iff]; intro q
  have hll (z : umbilicDomain) : umbilicMetric z (umbilicL z) (umbilicL z) = 0 := by
    rw [umbilicMetric_apply_eq]; simp [umbilicL, coordVec_apply]
  refine ⟨hll q, fun h0 ↦ ?_, leviCivitaConnection_self_eq_zero_of_coordVec umbilicDomain
    umbilicMetric umbilicL q fun i ↦ ?_⟩
  · have h1 := congrArg (fun v ↦ tangentCoordEquiv umbilicDomain q v 1) h0
    simp [umbilicL, coordVec_apply] at h1
  · rw [two_apply_leviCivitaConnection_eq]
    have hbri : mlieBracket 𝓘(ℝ, Euc4) umbilicL (coordVec umbilicDomain i) q = 0 :=
      mlieBracket_coordVec umbilicDomain 1 i q
    have hli (y : umbilicDomain) : umbilicMetric y (umbilicL y) (coordVec umbilicDomain i y) =
        if i = 0 then -1 else 0 := by
      rw [umbilicMetric_apply_eq]; fin_cases i <;> simp [umbilicL, coordVec_apply]
    rw [show mlieBracket 𝓘(ℝ, Euc4) umbilicL umbilicL q = 0 by simp, hbri, map_zero, map_zero,
      show (fun y ↦ umbilicMetric y (umbilicL y) (umbilicL y)) = fun _ ↦ (0 : ℝ) from funext hll,
      mvfderiv_const, show (fun y ↦ umbilicMetric y (umbilicL y) (coordVec umbilicDomain i y)) =
        fun _ ↦ if i = 0 then (-1 : ℝ) else 0 from funext hli, mvfderiv_const]; simp

private theorem slice_mem_umbilicDomain (x y : ℝ) : WithLp.toLp 2 ![0, 0, x, y] ∈ umbilicDomain :=
  by change ((WithLp.toLp 2 ![0, 0, x, y] : Euc4) 1 * _) ^ 2 + (_ * _) ^ 2 < 1 / 4; simp

private theorem umbilic_cov_coordVec_at_slice (x y : ℝ) (a b : Fin 4) :
    let q : umbilicDomain := ⟨WithLp.toLp 2 ![0, 0, x, y], slice_mem_umbilicDomain x y⟩
    umbilicMetric q (umbilicMetric.leviCivitaConnection umbilicL q
      (coordVec umbilicDomain a q)) (coordVec umbilicDomain b q) =
      if a = 2 ∧ b = 2 then x / 2 else if a = 3 ∧ b = 3 then -x / 2
      else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then y / 2 else 0 := by
  intro q; have h2 := two_apply_leviCivitaConnection_eq umbilicDomain umbilicMetric
    (coordVec umbilicDomain a) umbilicL (coordVec umbilicDomain b) q
  have hbr1 : mlieBracket 𝓘(ℝ, Euc4) umbilicL (coordVec umbilicDomain b) q = 0 :=
    mlieBracket_coordVec umbilicDomain 1 b q
  have hbr3 : mlieBracket 𝓘(ℝ, Euc4) (coordVec umbilicDomain a) umbilicL q = 0 :=
    mlieBracket_coordVec umbilicDomain a 1 q
  rw [hbr1, mlieBracket_coordVec umbilicDomain a b q, hbr3, map_zero, map_zero, map_zero] at h2
  have hl_pair (c : Fin 4) : (fun z : umbilicDomain ↦
      umbilicMetric z (umbilicL z) (coordVec umbilicDomain c z)) =
      fun _ ↦ if c = 0 then (-1 : ℝ) else 0 := funext fun z ↦ by
    rw [umbilicMetric_apply_eq]; fin_cases c <;> simp [umbilicL, coordVec_apply]
  have h1 : mvfderiv 𝓘(ℝ, Euc4) (fun z ↦ umbilicMetric z (umbilicL z) (coordVec umbilicDomain b z))
      q (coordVec umbilicDomain a q) = 0 := by rw [hl_pair b, mvfderiv_const]; simp
  have h3 : mvfderiv 𝓘(ℝ, Euc4) (fun z ↦ umbilicMetric z (coordVec umbilicDomain a z) (umbilicL z))
      q (coordVec umbilicDomain b q) = 0 := by
    rw [show (fun z ↦ umbilicMetric z (coordVec umbilicDomain a z) (umbilicL z)) =
      fun z ↦ umbilicMetric z (umbilicL z) (coordVec umbilicDomain a z) from
        funext fun z ↦ umbilicMetric.apply_comm z _ _, hl_pair a, mvfderiv_const]; simp
  let F : Euc4 → ℝ := fun p ↦ umbilicMat p a b
  have hfF (z : umbilicDomain) :
      umbilicMetric z (coordVec umbilicDomain a z) (coordVec umbilicDomain b z) = F z.1 := by
    rw [umbilicMetric, mkCoordMetric_apply]; simp [coordVec_apply, F]
  have hdiff : DifferentiableAt ℝ F q.1 := by
    have hp (k : Fin 4) := (EuclideanSpace.proj k : Euc4 →L[ℝ] ℝ).differentiableAt (x := q.1)
    dsimp only [F, umbilicMat]; split_ifs
    all_goals first | exact differentiableAt_const _ |
      exact (differentiableAt_const (1 : ℝ)).add ((hp 1).mul (hp 2)) |
      exact (differentiableAt_const (1 : ℝ)).sub ((hp 1).mul (hp 2)) | exact (hp 1).mul (hp 3)
  let df1 : ℝ := if a = 2 ∧ b = 2 then x else if a = 3 ∧ b = 3 then -x
    else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then y else 0
  have hpart1 : HasDerivAt (fun t : ℝ ↦ F (q.1 + t • EuclideanSpace.single 1 (1 : ℝ))) df1 0 := by
    have hF_eq : (fun t : ℝ ↦ F (q.1 + t • EuclideanSpace.single 1 (1 : ℝ))) =
        fun t : ℝ ↦ F q.1 + t * df1 := funext fun t ↦ by
      have hq1 : (q.1 + t • (EuclideanSpace.single 1 (1 : ℝ) : Euc4)) 1 = t := by
        simp [q, PiLp.add_apply, PiLp.smul_apply]
      have hq2 : (q.1 + t • (EuclideanSpace.single 1 (1 : ℝ) : Euc4)) 2 = x := by
        simp [q, PiLp.add_apply, PiLp.smul_apply]
      have hq3 : (q.1 + t • (EuclideanSpace.single 1 (1 : ℝ) : Euc4)) 3 = y := by
        simp [q, PiLp.add_apply, PiLp.smul_apply]
      have h01 : q.1 1 = 0 := rfl
      fin_cases a <;> fin_cases b <;>
        (dsimp only [F, df1, umbilicMat]; simp [hq1, hq2, hq3, h01]); ring
    rw [hF_eq]
    exact ((hasDerivAt_const (0 : ℝ) (F q.1)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const df1)).congr_deriv (by simp)
  have hmvf : mvfderiv 𝓘(ℝ, Euc4)
      (fun z ↦ umbilicMetric z (coordVec umbilicDomain a z) (coordVec umbilicDomain b z)) q
      (umbilicL q) = df1 := by
    let df0 : Fin 4 → ℝ := fun i ↦ fderiv ℝ F q.1 (EuclideanSpace.single i (1 : ℝ))
    have hpart (i : Fin 4) :
        HasDerivAt (fun t : ℝ ↦ F (q.1 + t • EuclideanSpace.single i (1 : ℝ))) (df0 i) 0 := by
      let eᵢ : Euc4 := EuclideanSpace.single i (1 : ℝ)
      have hline : HasDerivAt (fun t : ℝ ↦ q.1 + t • eᵢ) eᵢ 0 := by
        simpa [Pi.add_def] using
          (hasDerivAt_const (0 : ℝ) q.1).add ((hasDerivAt_id (0 : ℝ)).smul_const eᵢ)
      have hFd : HasFDerivAt F (fderiv ℝ F q.1) (q.1 + (0 : ℝ) • eᵢ) := by
        rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
      exact hFd.comp_hasDerivAt 0 hline
    rw [umbilicL, mvfderiv_coord_eq_sum_partial umbilicDomain hfF hdiff hpart
      (coordVec umbilicDomain 1 q)]
    simp only [Fin.sum_univ_four, coordVec_apply, one_mul, zero_mul, zero_add, add_zero,
      Fin.isValue, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    exact (hpart 1).deriv.symm.trans hpart1.deriv
  rw [h1, hmvf, h3] at h2; dsimp only [df1] at h2; split_ifs at h2 ⊢ <;> linarith

private theorem umbilic_cov_ortho_at_slice (x y : ℝ)
    {q : umbilicDomain} (hq : q = ⟨WithLp.toLp 2 ![0, 0, x, y], slice_mem_umbilicDomain x y⟩)
    {v w : TangentSpace 𝓘(ℝ, Euc4) q}
    (hv : umbilicMetric q v (umbilicL q) = 0) (hw : umbilicMetric q w (umbilicL q) = 0) :
    let eqv := tangentCoordEquiv umbilicDomain q
    umbilicMetric q (umbilicMetric.leviCivitaConnection umbilicL q v) w =
      (x / 2) * (eqv v 2 * eqv w 2 - eqv v 3 * eqv w 3) +
        (y / 2) * (eqv v 2 * eqv w 3 + eqv v 3 * eqv w 2) := by
  subst hq; intro eqv
  have hv0 : eqv v 0 = 0 := by
    rw [umbilicMetric_apply_eq] at hv; simp [umbilicL, coordVec_apply] at hv; linarith
  have hw0 : eqv w 0 = 0 := by
    rw [umbilicMetric_apply_eq] at hw; simp [umbilicL, coordVec_apply] at hw; linarith
  have hexp (u : TangentSpace 𝓘(ℝ, Euc4) _) :
      u = ∑ i : Fin 4, eqv u i • coordVec umbilicDomain i _ := eqv.injective <| by
    ext j; simp [eqv, map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, coordVec_apply]
  have hcs (a b : Fin 4) := umbilic_cov_coordVec_at_slice x y a b; dsimp only at hcs
  conv_lhs => rw [hexp v, hexp w]
  simp only [Fin.sum_univ_four, hv0, hw0, zero_smul, zero_add, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, hcs]; norm_num; ring

private theorem exists_umbilic_sign_witness_tetrad :
    ∃ (s α n : TVec(𝓘(ℝ, Euc4), Euc4, umbilicDomain)) (q₀ : umbilicDomain),
      IsNullTetrad umbilicMetric s umbilicL α n ∧
      umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (s q₀)) (s q₀) -
        umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (α q₀)) (α q₀) = 2 ∧
      umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (s q₀)) (α q₀) +
        umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (α q₀)) (s q₀) = 2 := by
  have hp_pos (p) (hp : p ∈ umbilicDomain) : 0 < 1 + p 1 * p 2 ∧
      0 < 1 - (p 1 * p 2) ^ 2 - (p 1 * p 3) ^ 2 := by
    change (p 1 * p 2) ^ 2 + (p 1 * p 3) ^ 2 < 1 / 4 at hp
    exact ⟨by nlinarith [sq_nonneg (p 1 * p 2 + 1 / 2), sq_nonneg (p 1 * p 3)], by linarith⟩
  have hpr (k : Fin 4) := (EuclideanSpace.proj k : Euc4 →L[ℝ] ℝ).contDiff (n := ∞)
  have hc12 : ContDiff ℝ ∞ (fun p : Euc4 ↦ 1 + p 1 * p 2) :=
    contDiff_const.add ((hpr 1).mul (hpr 2))
  have hc13 : ContDiff ℝ ∞ (fun p : Euc4 ↦ p 1 * p 3) := (hpr 1).mul (hpr 3)
  have hcdet : ContDiff ℝ ∞ (fun p : Euc4 ↦ 1 - (p 1 * p 2) ^ 2 - (p 1 * p 3) ^ 2) :=
    (contDiff_const.sub (((hpr 1).mul (hpr 2)).pow 2)).sub (hc13.pow 2)
  have hsq12 : ContDiffOn ℝ ∞ (fun p : Euc4 ↦ Real.sqrt (1 + p 1 * p 2)) umbilicDomain :=
    fun p hp ↦ ((Real.contDiffAt_sqrt (hp_pos p hp).1.ne').comp p hc12.contDiffAt).contDiffWithinAt
  have hinv12 : ContDiffOn ℝ ∞ (fun p : Euc4 ↦ (Real.sqrt (1 + p 1 * p 2))⁻¹) umbilicDomain :=
    fun p hp ↦ (hsq12 p hp).inv (Real.sqrt_ne_zero'.mpr (hp_pos p hp).1)
  have hinvdet : ContDiffOn ℝ ∞
      (fun p : Euc4 ↦ (Real.sqrt (1 - (p 1 * p 2) ^ 2 - (p 1 * p 3) ^ 2))⁻¹) umbilicDomain :=
    fun p hp ↦ (((Real.contDiffAt_sqrt (hp_pos p hp).2.ne').comp p hcdet.contDiffAt).inv
      (Real.sqrt_ne_zero'.mpr (hp_pos p hp).2)).contDiffWithinAt
  let s : TVec(𝓘(ℝ, Euc4), Euc4, umbilicDomain) := mkCoordVecField umbilicDomain
    ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ (Real.sqrt (1 + p 1 * p 2))⁻¹, fun _ ↦ 0]
    fun i ↦ by fin_cases i <;> first | exact contDiffOn_const | exact hinv12
  let α : TVec(𝓘(ℝ, Euc4), Euc4, umbilicDomain) := mkCoordVecField umbilicDomain
    ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ -(p 1 * p 3) * (Real.sqrt (1 + p 1 * p 2))⁻¹ *
        (Real.sqrt (1 - (p 1 * p 2) ^ 2 - (p 1 * p 3) ^ 2))⁻¹,
      fun p ↦ Real.sqrt (1 + p 1 * p 2) * (Real.sqrt (1 - (p 1 * p 2) ^ 2 - (p 1 * p 3) ^ 2))⁻¹]
    fun i ↦ by
      fin_cases i; exacts [contDiffOn_const, contDiffOn_const,
        (hc13.contDiffOn.neg.mul hinv12).mul hinvdet, hsq12.mul hinvdet]
  let n : TVec(𝓘(ℝ, Euc4), Euc4, umbilicDomain) := coordVec umbilicDomain 0
  have htet : IsNullTetrad umbilicMetric s umbilicL α n := by
    rw [isNullTetrad_iff]; intro q; obtain ⟨hpos1, hpos2⟩ := hp_pos q.1 q.2
    let r1 := Real.sqrt (1 + q.1 1 * q.1 2)
    let r2 := Real.sqrt (1 - (q.1 1 * q.1 2) ^ 2 - (q.1 1 * q.1 3) ^ 2)
    have hsq1 : r1 ^ 2 = 1 + q.1 1 * q.1 2 := Real.sq_sqrt hpos1.le
    have hsq2 : r2 ^ 2 = 1 - (q.1 1 * q.1 2) ^ 2 - (q.1 1 * q.1 3) ^ 2 := Real.sq_sqrt hpos2.le
    have hnz1 : r1 ≠ 0 := Real.sqrt_ne_zero'.mpr hpos1
    have hnz2 : r2 ≠ 0 := Real.sqrt_ne_zero'.mpr hpos2
    have hs0 : tangentCoordEquiv umbilicDomain q (s q) 0 = 0 := mkCoordVecField_apply ..
    have hs1 : tangentCoordEquiv umbilicDomain q (s q) 1 = 0 := mkCoordVecField_apply ..
    have hs2 : tangentCoordEquiv umbilicDomain q (s q) 2 = r1⁻¹ := mkCoordVecField_apply ..
    have hs3 : tangentCoordEquiv umbilicDomain q (s q) 3 = 0 := mkCoordVecField_apply ..
    have hα0 : tangentCoordEquiv umbilicDomain q (α q) 0 = 0 := mkCoordVecField_apply ..
    have hα1 : tangentCoordEquiv umbilicDomain q (α q) 1 = 0 := mkCoordVecField_apply ..
    have hα2 : tangentCoordEquiv umbilicDomain q (α q) 2 = -(q.1 1 * q.1 3) * r1⁻¹ * r2⁻¹ :=
      mkCoordVecField_apply ..
    have hα3 : tangentCoordEquiv umbilicDomain q (α q) 3 = r1 * r2⁻¹ := mkCoordVecField_apply ..
    have hnq (j : Fin 4) := coordVec_apply umbilicDomain 0 j q
    have hlq (j : Fin 4) := coordVec_apply umbilicDomain 1 j q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [umbilicMetric_apply_eq]
    all_goals simp only [hs0, hs1, hs2, hs3, hα0, hα1, hα2, hα3, umbilicL, n, hnq, hlq]
    · field_simp [hnz1]; linear_combination -hsq1
    · field_simp [hnz1, hnz2]; rw [show r1 ^ 4 = (r1 ^ 2) ^ 2 by ring, hsq1, hsq2]; ring
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · field_simp [hnz1, hnz2]; linear_combination (q.1 1 * q.1 3) * hsq1
    · norm_num
    · norm_num
    · norm_num
  let q₀ : umbilicDomain := ⟨WithLp.toLp 2 ![0, 0, 2, 2], slice_mem_umbilicDomain 2 2⟩
  have hq0 : q₀.1 1 = 0 := rfl
  have hs_q₀ : s q₀ = coordVec umbilicDomain 2 q₀ := (tangentCoordEquiv umbilicDomain q₀).injective
    (by ext j; fin_cases j <;> simp [s, mkCoordVecField_apply, coordVec_apply, hq0])
  have hα_q₀ : α q₀ = coordVec umbilicDomain 3 q₀ := (tangentCoordEquiv umbilicDomain q₀).injective
    (by ext j; fin_cases j <;> simp [α, mkCoordVecField_apply, coordVec_apply, hq0])
  have h22 := umbilic_cov_coordVec_at_slice 2 2 2 2
  have h33 := umbilic_cov_coordVec_at_slice 2 2 3 3
  have h23 := umbilic_cov_coordVec_at_slice 2 2 2 3
  have h32 := umbilic_cov_coordVec_at_slice 2 2 3 2
  dsimp only at h22 h33 h23 h32; norm_num at h22 h33 h23 h32
  exact ⟨s, α, n, q₀, htet, by rw [hs_q₀, hα_q₀, h22, h33]; norm_num,
    by rw [hs_q₀, hα_q₀, h23, h32]; norm_num⟩

/-- Genuine-carrier counterexample to the printed sign in the rotation-angle formula. -/
theorem errata_rotangle_sign_counterexample :
    ∃ (s α n : TVec(𝓘(ℝ, Euc4), Euc4, umbilicDomain)) (q₀ : umbilicDomain),
      IsLorentzianMetric 3 umbilicMetric ∧ IsNullGeodesicField umbilicMetric umbilicL ∧
      IsNullTetrad umbilicMetric s umbilicL α n ∧
      let A := umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (s q₀)) (s q₀) -
        umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (α q₀)) (α q₀)
      let B := umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (s q₀)) (α q₀) +
        umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀ (α q₀)) (s q₀)
      A ≠ 0 ∧ B ≠ 0 ∧ Real.tan (2 * (Real.pi / 8)) = A / B ∧
      umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀
          (Real.cos (Real.pi / 8) • s q₀ + Real.sin (Real.pi / 8) • α q₀))
          (Real.cos (Real.pi / 8) • s q₀ + Real.sin (Real.pi / 8) • α q₀) ≠
        umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀
            ((-Real.sin (Real.pi / 8)) • s q₀ + Real.cos (Real.pi / 8) • α q₀))
          ((-Real.sin (Real.pi / 8)) • s q₀ + Real.cos (Real.pi / 8) • α q₀) ∧
      Real.tan (2 * (-Real.pi / 8)) = -A / B ∧
      umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀
          (Real.cos (-Real.pi / 8) • s q₀ + Real.sin (-Real.pi / 8) • α q₀))
          (Real.cos (-Real.pi / 8) • s q₀ + Real.sin (-Real.pi / 8) • α q₀) =
        umbilicMetric q₀ (umbilicMetric.leviCivitaConnection umbilicL q₀
            ((-Real.sin (-Real.pi / 8)) • s q₀ + Real.cos (-Real.pi / 8) • α q₀))
          ((-Real.sin (-Real.pi / 8)) • s q₀ + Real.cos (-Real.pi / 8) • α q₀) := by
  obtain ⟨s, α, n, q₀, htet, hA, hB⟩ := exists_umbilic_sign_witness_tetrad
  refine ⟨s, α, n, q₀, isLorentzianMetric_umbilicMetric, isNullGeodesicField_umbilicL, htet, ?_⟩
  dsimp only; refine ⟨by rw [hA]; norm_num, by rw [hB]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four, hA, hB]; norm_num
  · rw [ne_eq, rotated_equipartition_iff, hA, hB, show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    intro hbad; have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  · rw [show 2 * (-Real.pi / 8) = -(Real.pi / 4) by ring, Real.tan_neg, Real.tan_pi_div_four,
      hA, hB]; norm_num
  · rw [rotated_equipartition_iff, hA, hB, show 2 * (-Real.pi / 8) = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

private theorem ortho_unit_circle_eq {r c sn s₂ s₃ a₂ a₃ : ℝ} (hr : r ≠ 0)
    (hs : s₂ ^ 2 + s₃ ^ 2 = 1) (ha : a₂ ^ 2 + a₃ ^ 2 = 1) (ho : s₂ * a₂ + s₃ * a₃ = 0)
    (heq : (r * c / 2) * (s₂ * s₂ - s₃ * s₃) + (r * sn / 2) * (s₂ * s₃ + s₃ * s₂) -
      ((r * c / 2) * (a₂ * a₂ - a₃ * a₃) + (r * sn / 2) * (a₂ * a₃ + a₃ * a₂)) = 0) :
    (s₂ ^ 2 - s₃ ^ 2) * c + 2 * s₂ * s₃ * sn = 0 := by
  have h1 : s₂ ^ 2 - a₃ ^ 2 = 0 := by
    linear_combination (s₂ * a₂ - s₃ * a₃) * ho - s₂ ^ 2 * ha + a₃ ^ 2 * hs
  have hrel1 : a₂ ^ 2 - a₃ ^ 2 + (s₂ ^ 2 - s₃ ^ 2) = 0 := by linear_combination ha - hs + 2 * h1
  have hrel2 : a₂ * a₃ + s₂ * s₃ = 0 := by
    linear_combination (s₂ * a₃ + s₃ * a₂) * ho - (a₂ * a₃) * hs - (s₂ * s₃) * ha
  exact (mul_eq_zero.mp (by
    linear_combination heq + (r * c / 2) * hrel1 + (r * sn) * hrel2 :
    r * ((s₂ ^ 2 - s₃ ^ 2) * c + 2 * s₂ * s₃ * sn) = 0)).resolve_left hr

private theorem const_of_continuous_sq_eq_one {g : ℝ → ℝ} (hg : Continuous g)
    (hsq : ∀ t, g t ^ 2 = 1) (t : ℝ) : g t = g 0 := by
  by_contra hne
  have hd : (g t - g 0) * (g t + g 0) = 0 := by linear_combination hsq t - hsq 0
  have hneg := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne))
  have h0mem : (0 : ℝ) ∈ Set.uIcc (g 0) (g t) := by
    rw [hneg]; rcases le_total (g 0) (-g 0) with hle | hle
    · rw [Set.uIcc_of_le hle]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_ge hle]; exact ⟨by linarith, by linarith⟩
  obtain ⟨τ, _, hτ0⟩ := intermediate_value_uIcc hg.continuousOn h0mem
  have h1 := hsq τ; rw [hτ0] at h1; norm_num at h1

private theorem no_continuous_half_winding_unit (s₂ s₃ : ℝ → ℝ)
    (hs₂ : Continuous s₂) (hs₃ : Continuous s₃)
    (hper₂ : s₂ (2 * Real.pi) = s₂ 0) (hper₃ : s₃ (2 * Real.pi) = s₃ 0)
    (hunit : ∀ φ : ℝ, s₂ φ ^ 2 + s₃ φ ^ 2 = 1 ∧
      (s₂ φ ^ 2 - s₃ φ ^ 2) * Real.cos φ + 2 * s₂ φ * s₃ φ * Real.sin φ = 0) : False := by
  let u : ℝ → ℂ := fun φ ↦ ⟨s₂ φ, s₃ φ⟩
  let q : ℝ → ℂ := fun φ ↦ u φ * Complex.exp ((-(φ / 2 : ℝ) : ℂ) * Complex.I)
  let z : ℝ → ℂ := fun φ ↦ q φ ^ 2
  have hu_cont : Continuous u := by
    rw [show u = fun φ ↦ Complex.equivRealProdCLM.symm (s₂ φ, s₃ φ) from funext fun φ ↦ by
      rw [Complex.equivRealProdCLM_symm_apply]; apply Complex.ext <;> simp [u]]
    exact Complex.equivRealProdCLM.symm.continuous.comp (hs₂.prodMk hs₃)
  have hq_cont : Continuous q := hu_cont.mul <| Complex.continuous_exp.comp <|
    ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).neg).mul continuous_const
  have hz_eq (φ : ℝ) : z φ = u φ ^ 2 * Complex.exp ((-φ : ℝ) * Complex.I) := by
    dsimp only [z, q]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hz_re (φ : ℝ) : (z φ).re = 0 := by
    rw [hz_eq, show Complex.exp ((-φ : ℝ) * Complex.I) =
      ((Real.cos φ : ℝ) : ℂ) + ((-Real.sin φ : ℝ) : ℂ) * Complex.I by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg]]
    refine (?_ : _ = (s₂ φ ^ 2 - s₃ φ ^ 2) * Real.cos φ + 2 * s₂ φ * s₃ φ * Real.sin φ).trans
      (hunit φ).2
    simp only [u, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hz_im_sq (φ : ℝ) : (z φ).im ^ 2 = 1 := by
    have hnsq : Complex.normSq (z φ) = 1 := by
      rw [hz_eq, map_mul, map_pow, show Complex.normSq (u φ) = 1 by
          simp only [Complex.normSq_apply, u]; linear_combination (hunit φ).1,
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [Complex.normSq_apply, hz_re φ] at hnsq; nlinarith
  have hz_const (φ : ℝ) : z φ = z 0 := Complex.ext ((hz_re φ).trans (hz_re 0).symm)
    (const_of_continuous_sq_eq_one (Complex.continuous_im.comp (hq_cont.pow 2)) hz_im_sq φ)
  have hq0_re : (q 0 * star (q 0)).re = 1 := by
    rw [show q 0 = u 0 by simp [q]]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, u]
    linear_combination (hunit 0).1
  let f : ℝ → ℝ := fun φ ↦ (q φ * star (q 0)).re
  have hf_sq (φ : ℝ) : f φ ^ 2 = 1 := by
    rcases mul_eq_zero.mp (by linear_combination hz_const φ : (q φ - q 0) * (q φ + q 0) = 0) with
      h1 | h2
    · rw [show f φ = 1 by dsimp only [f]; rw [sub_eq_zero.mp h1, hq0_re]]; norm_num
    · rw [show f φ = -1 by dsimp only [f]; rw [eq_neg_of_add_eq_zero_left h2, neg_mul,
        Complex.neg_re, hq0_re]]; norm_num
  have hf2pi_pos : f (2 * Real.pi) = 1 :=
    (const_of_continuous_sq_eq_one (Complex.continuous_re.comp (hq_cont.mul continuous_const))
      hf_sq (2 * Real.pi)).trans hq0_re
  have hq2pi : q (2 * Real.pi) = -q 0 := by
    dsimp only [q]; rw [show u (2 * Real.pi) = u 0 from Complex.ext hper₂ hper₃,
      show (-(2 * Real.pi / 2 : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; simp
  have hf2pi_neg : f (2 * Real.pi) = -1 := by
    dsimp only [f]; rw [hq2pi, neg_mul, Complex.neg_re, hq0_re]
  linarith [hf2pi_pos, hf2pi_neg]

private theorem continuous_coord_liftU {V : Opens umbilicDomain} (s : TVec(𝓘(ℝ, Euc4), Euc4, V))
    {γ : ℝ → V} (hγ : Continuous γ) (j : Fin 4) :
    Continuous (fun φ : ℝ ↦ tangentCoordEquiv umbilicDomain (γ φ).1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) (γ φ) (s (γ φ))) j) := by
  have hsm : ContMDiff 𝓘(ℝ, Euc4) 𝓘(ℝ, ℝ) ∞
      (fun y : V ↦ tangentCoordEquiv umbilicDomain y.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) y (s y)) j) := fun y₀ ↦ by
    have h2 : ContMDiff 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent ∞
        (fun y : V ↦ TotalSpace.mk' Euc4 (y.1 : Euc4)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) y.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) y (s y)))) :=
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Euc4)) (U := umbilicDomain)).contMDiff_tangentMap
        le_rfl).comp (contMDiff_tangentSpaceOpenEquiv_lift s) |>.congr fun y ↦
          (tangentMap_subtype_val ⟨y.1, _⟩).symm
    have heq_triv : (fun y : V ↦ tangentCoordEquiv umbilicDomain y.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) y (s y))) =
        fun y : V ↦ (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4) : Euc4 → Type _) y₀.1.1
          ⟨y.1.1, tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) y.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) y (s y))⟩).2 := funext fun y ↦ by
      rw [trivializationAt_model_space_apply, tangentCoordEquiv_def]; rfl
    exact ((EuclideanSpace.proj j : Euc4 →L[ℝ] ℝ).contMDiff (n := ∞)).contMDiffAt.comp y₀
      ((contMDiffAt_totalSpace_iff.mp (h2 y₀)).2.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (congrFun heq_triv)))
  exact hsm.continuous.comp hγ

/-- Genuine-carrier topological obstruction to smooth local equipartition frames at an isolated
umbilic point on `(umbilicDomain, umbilicMetric, umbilicL)`. -/
theorem errata_theorem3_umbilic_no_smooth_frame :
    IsLorentzianMetric 3 umbilicMetric ∧ IsNullGeodesicField umbilicMetric umbilicL ∧
    ¬ ∃ (V : Opens umbilicDomain) (_ : umbilicOrigin ∈ V) (s α : TVec(𝓘(ℝ, Euc4), Euc4, V)),
        (∀ y : V,
          let gV := umbilicMetric.restrictOpenTangentSpace V; let lV := restrictSection V umbilicL
          gV y (s y) (s y) = 1 ∧ gV y (α y) (α y) = 1 ∧ gV y (s y) (α y) = 0 ∧
            gV y (s y) (lV y) = 0 ∧ gV y (α y) (lV y) = 0) ∧
        AdmitsEquipartition (umbilicMetric.restrictOpenTangentSpace V)
          (restrictSection V umbilicL) s α := by
  refine ⟨isLorentzianMetric_umbilicMetric, isNullGeodesicField_umbilicL, ?_⟩
  rintro ⟨V, h0V, s, α, horth, heq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (umbilicDomain.isOpen.isOpenMap_subtype_val V V.isOpen) (0 : Euc4) ⟨umbilicOrigin, h0V, rfl⟩
  let r : ℝ := min (ε / 2) (1 / 4); have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  let γ0 : ℝ → Euc4 := fun φ ↦ (r * Real.cos φ) • EuclideanSpace.single 2 (1 : ℝ) +
    (r * Real.sin φ) • EuclideanSpace.single 3 (1 : ℝ)
  have hγ_cont : Continuous γ0 := ((continuous_const.mul Real.continuous_cos).smul
    continuous_const).add ((continuous_const.mul Real.continuous_sin).smul continuous_const)
  have hγ0_val (φ : ℝ) : γ0 φ = WithLp.toLp 2 ![0, 0, r * Real.cos φ, r * Real.sin φ] := by
    ext i; fin_cases i <;> simp [γ0, PiLp.add_apply, PiLp.smul_apply]
  have hγ_ball (φ : ℝ) : γ0 φ ∈ Metric.ball (0 : Euc4) ε := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
      show ∑ i : Fin 4, ‖γ0 φ i‖ ^ 2 = r ^ 2 by
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, γ0, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply]; norm_num
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq hr_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let γ : ℝ → V := fun φ ↦ ⟨⟨γ0 φ, hγ0_val φ ▸ slice_mem_umbilicDomain _ _⟩,
    let ⟨q, hqV, hqeq⟩ := hball (hγ_ball φ); (Subtype.ext hqeq : q = ⟨γ0 φ, _⟩) ▸ hqV⟩
  have hγV_cont : Continuous γ := Continuous.subtype_mk (Continuous.subtype_mk hγ_cont _) _
  let liftU (Z : TVec(𝓘(ℝ, Euc4), Euc4, V)) (φ : ℝ) :=
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc4)) (γ φ) (Z (γ φ))
  let s₂ (φ : ℝ) := tangentCoordEquiv umbilicDomain (γ φ).1 (liftU s φ) 2
  let s₃ (φ : ℝ) := tangentCoordEquiv umbilicDomain (γ φ).1 (liftU s φ) 3
  have hγ_per : γ (2 * Real.pi) = γ 0 := by
    apply Subtype.ext; apply Subtype.ext; ext i; simp [γ, γ0, Real.cos_two_pi, Real.sin_two_pi]
  refine no_continuous_half_winding_unit s₂ s₃ (continuous_coord_liftU s hγV_cont 2)
    (continuous_coord_liftU s hγV_cont 3) (by dsimp only [s₂, liftU]; rw [hγ_per])
    (by dsimp only [s₃, liftU]; rw [hγ_per]) fun φ ↦ ?_
  obtain ⟨hss, hαα, hsα, hsl, hαl⟩ := horth (γ φ)
  rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply] at hss hαα hsα hsl hαl
  rw [tangentSpaceOpenEquiv_restrictSection] at hsl hαl
  have heqφ := (admitsEquipartition_iff _ _ _ _).mp heq (γ φ)
  have hs0 : tangentCoordEquiv umbilicDomain (γ φ).1 (liftU s φ) 0 = 0 := by
    have h : umbilicMetric (γ φ).1 (liftU s φ) (umbilicL (γ φ).1) = 0 := hsl
    rw [umbilicMetric_apply_eq] at h; simp [umbilicL, coordVec_apply] at h; linarith
  have hα0 : tangentCoordEquiv umbilicDomain (γ φ).1 (liftU α φ) 0 = 0 := by
    have h : umbilicMetric (γ φ).1 (liftU α φ) (umbilicL (γ φ).1) = 0 := hαl
    rw [umbilicMetric_apply_eq] at h; simp [umbilicL, coordVec_apply] at h; linarith
  have hq1 : (γ φ).1.1 1 = 0 := by simp [γ, γ0, PiLp.add_apply, PiLp.smul_apply]
  have hss' : s₂ φ ^ 2 + s₃ φ ^ 2 = 1 := by
    have h : umbilicMetric (γ φ).1 (liftU s φ) (liftU s φ) = 1 := hss
    rw [umbilicMetric_apply_eq, hq1, hs0] at h; dsimp only [s₂, s₃]; linarith
  have hαα' : tangentCoordEquiv umbilicDomain (γ φ).1 (liftU α φ) 2 ^ 2 +
      tangentCoordEquiv umbilicDomain (γ φ).1 (liftU α φ) 3 ^ 2 = 1 := by
    have h : umbilicMetric (γ φ).1 (liftU α φ) (liftU α φ) = 1 := hαα
    rw [umbilicMetric_apply_eq, hq1, hα0] at h; linarith
  have hsα' : s₂ φ * tangentCoordEquiv umbilicDomain (γ φ).1 (liftU α φ) 2 +
      s₃ φ * tangentCoordEquiv umbilicDomain (γ φ).1 (liftU α φ) 3 = 0 := by
    have h : umbilicMetric (γ φ).1 (liftU s φ) (liftU α φ) = 0 := hsα
    rw [umbilicMetric_apply_eq, hq1, hs0, hα0] at h; dsimp only [s₂, s₃]; linarith
  rw [g_restrict_cov_apply (I := 𝓘(ℝ, Euc4)) umbilicMetric V umbilicL (γ φ),
    g_restrict_cov_apply (I := 𝓘(ℝ, Euc4)) umbilicMetric V umbilicL (γ φ)] at heqφ
  have hγq : (γ φ).1 = ⟨WithLp.toLp 2 ![0, 0, r * Real.cos φ, r * Real.sin φ],
      slice_mem_umbilicDomain (r * Real.cos φ) (r * Real.sin φ)⟩ := Subtype.ext (hγ0_val φ)
  have hcs1 := umbilic_cov_ortho_at_slice (r * Real.cos φ) (r * Real.sin φ) hγq hsl hsl
  have hcs2 := umbilic_cov_ortho_at_slice (r * Real.cos φ) (r * Real.sin φ) hγq hαl hαl
  dsimp only at hcs1 hcs2; rw [hcs1, hcs2] at heqφ
  exact ⟨hss', ortho_unit_circle_eq hr_pos.ne' hss' hαα' hsα' (sub_eq_zero.mpr heqφ)⟩

end UmbilicErrataCounterexamples
end Papers.arxiv_2603_14046
end
