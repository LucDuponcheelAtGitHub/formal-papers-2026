module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Papers.arxiv_2608_27106.Defs
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
/-!
# Section 6.1 Foundations: Banach Continuity, Assumptions, and `p ≠ 2` Impossibility
Foundational definitions and structural theorems for Section 6.1 of `arXiv:2608.27106v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Baire-category continuity & interior subdifferentiability for proper convex lsc functionals;
- Banach dual optimality Eq. (52) (L1303), `(A6)`, `(A7')`, `(A10)`/`(A11)`, and `(A5)`;
- Formal impossibility disproofs showing conjugate `(A10)`/`(A11)` fails for `p ≠ 2` and `(A4)`
  forces affine `G` for `p > 2`.
-/
public section
open Filter Finset Function Metric Set Topology
open ContinuousLinearMap (precomp)
open NormedSpace (inclusionInDoubleDual)
open TauCeti (fenchelConjugate subdifferential mem_subdifferential_iff
  mem_subdifferential_coe_iff)
open VariationalAnalysis (InGamma0 IsSupercoercive)
namespace Papers.arxiv_2608_27106
local notation "DP(" Z ")" => LinearMap.flip (topDualPairing ℝ Z)
local notation "SD(" Z ")" => StrongDual ℝ Z
local notation "Φ(" Z ")" => inclusionInDoubleDual ℝ Z
local notation "Conj(" Z ")" => fenchelConjugate (LinearMap.flip (topDualPairing ℝ Z))
local notation "Sub(" Z ")" => subdifferential (LinearMap.flip (topDualPairing ℝ Z))
/-! ### Banach-space convex continuity and interior subdifferentiability bridge -/
section BanachConvexBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma inGamma0_exists_ball_le_of_mem_interior [CompleteSpace E] {φ : E → EReal}
    (hφ : InGamma0 φ) (hne : (interior {x : E | φ x ≠ ⊤}).Nonempty) :
    ∃ y₁ ∈ interior {x : E | φ x ≠ ⊤}, ∃ r > 0, ∃ M : ℝ, ∀ x ∈ ball y₁ r, φ x ≤ (M : EReal) := by
  let U : Set E := interior {x : E | φ x ≠ ⊤}; obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hcl⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  let F : ℕ → Set E := fun n ↦ {x : E | φ x ≤ (n : EReal)}
  have hF : ∀ n, IsClosed (F n) := fun n ↦
    (lowerSemicontinuous_iff_isClosed_preimage.mp hφ.lowerSemicontinuous) (n : EReal)
  have hcov : U ⊆ ⋃ n : ℕ, F n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (φ x).toReal; refine mem_iUnion.mpr ⟨n, ?_⟩
    change φ x ≤ (n : EReal)
    rw [← EReal.coe_toReal (interior_subset hx) (hφ.ne_bot x)]; exact_mod_cast hn
  have hex : ∃ n : ℕ, (interior (F n) ∩ U).Nonempty := by
    by_contra hnone; push Not at hnone
    have hd := dense_iInter_of_isOpen_nat
      (fun n ↦ (hF n).isOpen_compl.union isClosed_closedBall.isOpen_compl) fun n ↦
      dense_iff_inter_open.mpr fun V hV ⟨z₀, hz₀⟩ ↦ by
        by_cases hsub : V ⊆ closedBall x₀ δ
        · obtain ⟨z, hzV, hzF⟩ := Set.not_subset.mp fun hVF ↦
            (hnone n).subset ⟨mem_interior.mpr ⟨V, hVF, hV, hz₀⟩, hcl (hsub hz₀)⟩
          exact ⟨z, hzV, Or.inl hzF⟩
        · obtain ⟨z, hzV, hzc⟩ := Set.not_subset.mp hsub; exact ⟨z, hzV, Or.inr hzc⟩
    obtain ⟨y, hyb, hyi⟩ := dense_iff_inter_open.mp hd (ball x₀ δ) isOpen_ball
      ⟨x₀, mem_ball_self hδ⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov (hcl (ball_subset_closedBall hyb)))
    exact (mem_iInter.mp hyi n).elim (· hn) (· (ball_subset_closedBall hyb))
  obtain ⟨n, y₁, hy₁, hy₁U⟩ := hex; obtain ⟨r, hr, hb⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) y₁ ⟨hy₁, hy₁U⟩
  exact ⟨y₁, hy₁U, r, hr, (n : ℝ), fun x hx ↦ interior_subset (hb hx).1⟩
/-- On a real Banach space, `x ↦ (φ x).toReal` of a proper convex lsc functional `φ` is
continuous on the interior of its effective domain. -/
theorem inGamma0_continuousOn_toReal_interior [CompleteSpace E] {φ : E → EReal}
    (hφ : InGamma0 φ) : ContinuousOn (fun x ↦ (φ x).toReal) (interior {x : E | φ x ≠ ⊤}) := by
  by_cases hne : (interior {x : E | φ x ≠ ⊤}).Nonempty
  · obtain ⟨y₁, hy₁U, r, hr, M, hM⟩ := inGamma0_exists_ball_le_of_mem_interior hφ hne
    have hconv := (TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot).subset interior_subset
      (TauCeti.convex_setOf_ne_top hφ.convex_epigraph).interior
    refine ((hconv.continuousOn_tfae isOpen_interior hne).out 4 2).mp ?_
    refine ⟨y₁, hy₁U, M, ?_⟩; rw [Filter.eventually_map]
    filter_upwards [Metric.ball_mem_nhds y₁ hr, isOpen_interior.mem_nhds hy₁U] with x hx hxu
    have hle := hM x hx
    rwa [← EReal.coe_toReal (interior_subset hxu) (hφ.ne_bot x), EReal.coe_le_coe_iff] at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty _
/-- On a real Banach space, every point in the interior of the effective domain of a proper
convex lsc functional admits a continuous linear subgradient. -/
theorem inGamma0_interior_effDom_subset_dom_subdifferential [CompleteSpace E] {φ : E → EReal}
    (hφ : InGamma0 φ) : interior {x : E | φ x ≠ ⊤} ⊆ {x : E | (Sub(E) φ x).Nonempty} := by
  intro x₀ hx₀; classical
  have hconv := (TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot).subset interior_subset
    (TauCeti.convex_setOf_ne_top hφ.convex_epigraph).interior
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite hconv (by simpa using hx₀)
    ((inGamma0_continuousOn_toReal_interior hφ).continuousAt (isOpen_interior.mem_nhds hx₀))
  refine ⟨ℓ, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le DP(E)
    hφ.ne_bot (interior_subset hx₀)).mpr fun x' hx' ↦ ?_⟩
  let z : E := x' + (1 / 2 : ℝ) • (x₀ - x')
  have hite := (TauCeti.mem_subdifferential_ite_iff DP(E) hx₀).mp hℓ z
    ((TauCeti.convex_setOf_ne_top hφ.convex_epigraph).add_smul_sub_mem_interior hx' hx₀
      ⟨by norm_num, by norm_num⟩)
  rw [LinearMap.flip_apply, topDualPairing_apply,
    show z - x₀ = (1 / 2 : ℝ) • (x' - x₀) by dsimp [z]; rw [smul_sub]; module,
    map_smul, smul_eq_mul] at hite
  have hc := (TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot).2 hx' (interior_subset hx₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • x₀ = z by dsimp [z]; rw [smul_sub]; module] at hc
  simp only [smul_eq_mul] at hc; rw [LinearMap.flip_apply, topDualPairing_apply]; linarith
/-- Canonical subgradient selector returning an element of `∂φ(x)` when nonempty and `0` else. -/
noncomputable def banachSubgrad (φ : E → EReal) (x : E) : SD(E) := by
  classical exact if h : (Sub(E) φ x).Nonempty then Classical.choose h else 0
theorem banachSubgrad_def (φ : E → EReal) (x : E) : banachSubgrad φ x =
    @dite (SD(E)) (Sub(E) φ x).Nonempty (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by classical rfl
/-- When `∂φ(x)` is nonempty, `banachSubgrad φ x` lies in `∂φ(x)`. -/
theorem banachSubgrad_mem_subdifferential_of_nonempty {φ : E → EReal} {x : E}
    (hne : (Sub(E) φ x).Nonempty) : banachSubgrad φ x ∈ Sub(E) φ x := by classical
  rw [banachSubgrad_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Classical.choose_spec hne
/-- At any interior effective-domain point on a Banach space, `banachSubgrad φ x ∈ ∂φ(x)`. -/
theorem banachSubgrad_mem_subdifferential [CompleteSpace E] {φ : E → EReal} (hφ : InGamma0 φ)
    {x : E} (hx : x ∈ interior {z : E | φ z ≠ ⊤}) : banachSubgrad φ x ∈ Sub(E) φ x :=
  banachSubgrad_mem_subdifferential_of_nonempty
    (inGamma0_interior_effDom_subset_dom_subdifferential hφ hx)
/-- When `∂φ(x)` is a subsingleton, `banachSubgrad φ x` equals any member `ξ ∈ ∂φ(x)`. -/
theorem banachSubgrad_eq_of_mem {φ : E → EReal} {x : E} (hsub : Set.Subsingleton (Sub(E) φ x))
    {ξ : SD(E)} (hξ : ξ ∈ Sub(E) φ x) : banachSubgrad φ x = ξ :=
  hsub (banachSubgrad_mem_subdifferential_of_nonempty ⟨ξ, hξ⟩) hξ
/-- The Fenchel conjugate of any proper convex lsc functional on a real normed space belongs to
`Γ₀(StrongDual ℝ E)`. -/
theorem inGamma0_fenchelConjugate_banach {H : E → EReal} (hH : InGamma0 H) :
    InGamma0 (Conj(E) H) := by
  obtain ⟨y₀, hy₀⟩ := hH.exists_ne_top
  obtain ⟨ℓ, c, haff, -⟩ := TauCeti.exists_affine_le_of_lt hH.convex_epigraph
    hH.lowerSemicontinuous hH.ne_bot (x₀ := y₀) (t := (H y₀).toReal - 1)
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hy₀ (hH.ne_bot y₀)))
  refine ⟨⟨fun v ↦ TauCeti.fenchelConjugate_ne_bot DP(E) hy₀ v, ℓ,
    ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) (TauCeti.fenchelConjugate_le DP(E) fun y ↦ ?_)⟩,
    TauCeti.lowerSemicontinuous_fenchelConjugate DP(E)
      (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ y).continuous) H,
    TauCeti.convex_epigraph_fenchelConjugate DP(E) H⟩
  rw [LinearMap.flip_apply, topDualPairing_apply]; rcases eq_or_ne (H y) ⊤ with htop | hfin
  · rw [htop, EReal.sub_top]; exact bot_le
  · have hle := haff y; rw [← EReal.coe_toReal hfin (hH.ne_bot y), EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_toReal hfin (hH.ne_bot y), ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
/-- For globally Fréchet differentiable convex `G : E → ℝ`, `∂G(u) = {fderiv ℝ G u}`. -/
theorem subdifferential_coe_eq_singleton_fderiv {G : E → ℝ} (hG_diff : Differentiable ℝ G)
    (hG_conv : ConvexOn ℝ Set.univ G) (u : E) :
    Sub(E) (fun z ↦ (G z : EReal)) u = {fderiv ℝ G u} := by
  ext ξ; rw [Set.mem_singleton_iff]
  exact ⟨fun hξ ↦ ContinuousLinearMap.ext fun v ↦
      ((TauCeti.fderiv_apply_eq_of_mem_subdifferential DP(E) hξ
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hG_diff u) v).symm).trans rfl,
    fun h ↦ h ▸ TauCeti.mem_subdifferential_of_hasFDerivAt DP(E)
      (by simpa using hG_conv.convex_epigraph) (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) (hG_diff u).hasFDerivAt fun _ ↦ rfl⟩
end BanachConvexBridge
/-! ### Banach dual optimality, source condition, reference functions, and noise bounds -/
section BanachAssumptions
section SingleSpaceDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Essential smoothness of `φ : E → EReal` in a real normed space: nonempty effective-domain
interior, single-valued subdifferential, and empty subdifferential outside `interior (dom φ)`. -/
@[expose]
def IsBanachEssentiallySmooth (φ : E → EReal) : Prop :=
  (interior {x : E | φ x ≠ ⊤}).Nonempty ∧ (∀ x : E, Set.Subsingleton (Sub(E) φ x)) ∧
    ∀ x : E, x ∉ interior {z : E | φ z ≠ ⊤} → Sub(E) φ x = ∅
theorem isBanachEssentiallySmooth_def (φ : E → EReal) : IsBanachEssentiallySmooth φ =
    ((interior {x : E | φ x ≠ ⊤}).Nonempty ∧ (∀ x : E, Set.Subsingleton (Sub(E) φ x)) ∧
      ∀ x : E, x ∉ interior {z : E | φ z ≠ ⊤} → Sub(E) φ x = ∅) := rfl
@[simp, grind =] theorem isBanachEssentiallySmooth_iff {φ : E → EReal} :
    IsBanachEssentiallySmooth φ ↔
      (interior {x : E | φ x ≠ ⊤}).Nonempty ∧ (∀ x : E, Set.Subsingleton (Sub(E) φ x)) ∧
      ∀ x : E, x ∉ interior {z : E | φ z ≠ ⊤} → Sub(E) φ x = ∅ := Iff.rfl
/-- For `φ ∈ Γ₀(E)` with nonempty domain interior, single-valued subdifferentials automatically
imply emptiness outside `interior (dom φ)` (by Hahn–Banach separation). -/
theorem isBanachEssentiallySmooth_of_inGamma0 {φ : E → EReal} (hφ : InGamma0 φ)
    (hne : (interior {x : E | φ x ≠ ⊤}).Nonempty)
    (hsub : ∀ x : E, Set.Subsingleton (Sub(E) φ x)) : IsBanachEssentiallySmooth φ := by
  refine ⟨hne, hsub, fun x hx ↦ Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_⟩
  have hx_dom : φ x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential DP(E) hξ
  obtain ⟨η, hη_ne, hη_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (TauCeti.convex_setOf_ne_top hφ.convex_epigraph) hx hne
  have hξ_add : ξ + η ∈ Sub(E) φ x :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le DP(E) hφ.ne_bot hx_dom).mpr fun z hz ↦ by
      have h1 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le DP(E)
        hφ.ne_bot hx_dom).mp hξ z hz
      have h2 := hη_le z hz
      rw [LinearMap.flip_apply, topDualPairing_apply, map_sub] at h1
      rw [LinearMap.flip_apply, topDualPairing_apply, add_apply, map_sub, map_sub]
      linarith
  have heq : ξ = ξ + η := hsub x hξ hξ_add
  exact hη_ne (by simpa using congrArg (fun ℓ ↦ ℓ - ξ) heq.symm)
/-- Essential strict convexity of `φ : E → EReal` via essential smoothness of its conjugate. -/
@[expose]
def IsBanachEssentiallyStrictlyConvex (φ : E → EReal) : Prop :=
  (interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty ∧
    (∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y)) ∧
    ∀ y : SD(E), y ∉ interior {z : SD(E) | Conj(E) φ z ≠ ⊤} →
      Sub(SD(E)) (Conj(E) φ) y = ∅
theorem isBanachEssentiallyStrictlyConvex_def (φ : E → EReal) :
    IsBanachEssentiallyStrictlyConvex φ = ((interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty ∧
      (∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y)) ∧
      ∀ y : SD(E), y ∉ interior {z : SD(E) | Conj(E) φ z ≠ ⊤} →
        Sub(SD(E)) (Conj(E) φ) y = ∅) := rfl
@[simp, grind =] theorem isBanachEssentiallyStrictlyConvex_iff {φ : E → EReal} :
    IsBanachEssentiallyStrictlyConvex φ ↔ (interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty ∧
      (∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y)) ∧
      ∀ y : SD(E), y ∉ interior {z : SD(E) | Conj(E) φ z ≠ ⊤} →
        Sub(SD(E)) (Conj(E) φ) y = ∅ := Iff.rfl
/-- For `φ ∈ Γ₀(E)` whose conjugate has nonempty domain interior, single-valued conjugate
subdifferentials automatically imply emptiness outside `interior (dom φ*)`. -/
theorem isBanachEssentiallyStrictlyConvex_of_inGamma0 {φ : E → EReal} (hφ : InGamma0 φ)
    (hne : (interior {y : SD(E) | Conj(E) φ y ≠ ⊤}).Nonempty)
    (hsub : ∀ y : SD(E), Set.Subsingleton (Sub(SD(E)) (Conj(E) φ) y)) :
    IsBanachEssentiallyStrictlyConvex φ :=
  isBanachEssentiallySmooth_of_inGamma0 (inGamma0_fenchelConjugate_banach hφ) hne hsub
/-- `(p, μ)`-uniform convexity of `φ : E → EReal` via its Bregman divergence. -/
@[expose]
def IsUniformlyConvexSubgrad (φ : E → EReal) (p μ : ℝ) : Prop :=
  0 < μ ∧ ∀ u₁ u₂ : E, φ u₁ ≠ ⊤ → ∀ ξ ∈ Sub(E) φ u₂,
    μ / p * ‖u₁ - u₂‖ ^ p ≤ bregmanDiv DP(E) φ ξ u₁ u₂
theorem isUniformlyConvexSubgrad_def (φ : E → EReal) (p μ : ℝ) : IsUniformlyConvexSubgrad φ p μ =
    (0 < μ ∧ ∀ u₁ u₂ : E, φ u₁ ≠ ⊤ → ∀ ξ ∈ Sub(E) φ u₂,
      μ / p * ‖u₁ - u₂‖ ^ p ≤ bregmanDiv DP(E) φ ξ u₁ u₂) := rfl
@[simp, grind =] theorem isUniformlyConvexSubgrad_iff {φ : E → EReal} {p μ : ℝ} :
    IsUniformlyConvexSubgrad φ p μ ↔ 0 < μ ∧ ∀ u₁ u₂ : E, φ u₁ ≠ ⊤ → ∀ ξ ∈ Sub(E) φ u₂,
      μ / p * ‖u₁ - u₂‖ ^ p ≤ bregmanDiv DP(E) φ ξ u₁ u₂ := Iff.rfl
/-- Symmetric Bregman lower bound `2 * μ / p * ‖u₁ - u₂‖ ^ p ≤ D_φ^s(u₁, u₂)`. -/
theorem IsUniformlyConvexSubgrad.symmBregmanDiv_ge {φ : E → EReal} {p μ : ℝ}
    (hφ : IsUniformlyConvexSubgrad φ p μ) {u₁ u₂ : E} {ξ₁ ξ₂ : SD(E)} (hξ₁ : ξ₁ ∈ Sub(E) φ u₁)
    (hξ₂ : ξ₂ ∈ Sub(E) φ u₂) :
    2 * μ / p * ‖u₁ - u₂‖ ^ p ≤ symmBregmanDiv DP(E) φ ξ₁ ξ₂ u₁ u₂ := by
  have h1 := hφ.2 u₁ u₂ (TauCeti.ne_top_of_mem_subdifferential _ hξ₁) ξ₂ hξ₂
  have h2 := hφ.2 u₂ u₁ (TauCeti.ne_top_of_mem_subdifferential _ hξ₂) ξ₁ hξ₁
  rw [norm_sub_rev] at h2; rw [symmBregmanDiv_def]; ring_nf at h1 h2 ⊢; linarith
end SingleSpaceDefs
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Dual subgradient reciprocity in Banach spaces: `v ∈ ∂Hf(y)` iff `Φ(y) ∈ ∂Hf^*(v)`. -/
theorem banachDualInclusion_iff {Hf : Y → EReal} (hHf : InGamma0 Hf) (y : Y) (v : SD(Y)) :
    v ∈ Sub(Y) Hf y ↔ Φ(Y) y ∈ Sub(SD(Y)) (Conj(Y) Hf) v := by
  have hbiconj : fenchelConjugate (topDualPairing ℝ Y) (Conj(Y) Hf) y = Hf y :=
    congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := DP(Y))
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hHf.convex_epigraph hHf.lowerSemicontinuous hHf.ne_bot) y
  refine (TauCeti.mem_subdifferential_fenchelConjugate_iff (B := DP(Y)) (y := v)
    (by simpa only [LinearMap.flip_flip] using hbiconj)).symm.trans ?_
  simp only [mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply]; rfl
/-- Dual optimality inclusion in Banach spaces: `Φ(K u†) ∈ ∂Hf^*(v†)`. -/
theorem banachDualInclusion (K : X →L[ℝ] Y) {Hf : Y → EReal} (hHf : InGamma0 Hf) {uDag : X}
    {vDag : SD(Y)} (hvDag : vDag ∈ Sub(Y) Hf (K uDag)) :
    Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag :=
  (banachDualInclusion_iff hHf (K uDag) vDag).mp hvDag
/-- Dual optimality inclusion specialized to `exactDataFidelity f` when `K u† = f`. -/
theorem banachDualInclusion_exactDataFidelity (K : X →L[ℝ] Y) {f : Y} {uDag : X}
    (hKu : K uDag = f) (vDag : SD(Y)) :
    Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) (exactDataFidelity f)) vDag := by
  refine banachDualInclusion K (VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨⟨f, Set.mem_singleton f⟩, isClosed_singleton, convex_singleton f⟩) ?_
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨hKu, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, hKu, sub_self, map_zero]; rfl⟩
/-- Primal–dual source condition in Banach spaces: `-K^* v† ∈ ∂(R + G)(u†)`. -/
@[expose]
def SourceConditionBanach (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (uDag : X) (vDag : SD(Y)) :
    Prop := -(precomp ℝ K vDag) ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag
theorem sourceConditionBanach_def (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (uDag : X)
    (vDag : SD(Y)) : SourceConditionBanach K R G uDag vDag =
      (-(precomp ℝ K vDag) ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag) := rfl
@[simp, grind =] theorem sourceConditionBanach_iff {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {uDag : X} {vDag : SD(Y)} : SourceConditionBanach K R G uDag vDag ↔
      -(precomp ℝ K vDag) ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag := Iff.rfl
/-- Subgradient decomposition of `SourceConditionBanach`: `-(K^* v† + G'(u†)) ∈ ∂R(u†)`. -/
theorem sourceConditionBanach_decomp {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    (hR : InGamma0 R) (hG_diff : Differentiable ℝ G) (hG_conv : ConvexOn ℝ Set.univ G)
    {uDag : X} {vDag : SD(Y)} (hSC : SourceConditionBanach K R G uDag vDag) :
    -(precomp ℝ K vDag + fderiv ℝ G uDag) ∈ Sub(X) R uDag := by
  obtain ⟨x₀, hx₀⟩ := hR.exists_ne_top
  have hmem := (TauCeti.subdifferential_add_coe_of_continuousAt hR.convex_epigraph hR.ne_bot hx₀
    hG_conv hG_diff.continuous.continuousAt uDag) ▸ sourceConditionBanach_iff.mp hSC
  obtain ⟨ξ, hξ, η, hη, heq⟩ := Set.mem_add.mp hmem
  rw [subdifferential_coe_eq_singleton_fderiv hG_diff hG_conv uDag, Set.mem_singleton_iff] at hη
  subst hη; rwa [show ξ = -(precomp ℝ K vDag + fderiv ℝ G uDag) by
    rw [eq_neg_iff_add_eq_zero, add_left_comm, heq, add_neg_cancel]] at hξ
/-- Primal reference-function assumptions on `φ : X → EReal` relative to `R : X → EReal`. -/
@[expose]
def PrimalReferenceA10 (R φ : X → EReal) (p μ₁ : ℝ) : Prop :=
  InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧ IsBanachEssentiallyStrictlyConvex φ ∧
    {x : X | (Sub(X) R x).Nonempty} ⊆ interior {x : X | φ x ≠ ⊤} ∧
    (IsSupercoercive R ∨ IsSupercoercive φ) ∧ IsUniformlyConvexSubgrad φ p μ₁
theorem primalReferenceA10_def (R φ : X → EReal) (p μ₁ : ℝ) : PrimalReferenceA10 R φ p μ₁ =
    (InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧ IsBanachEssentiallyStrictlyConvex φ ∧
      {x : X | (Sub(X) R x).Nonempty} ⊆ interior {x : X | φ x ≠ ⊤} ∧
      (IsSupercoercive R ∨ IsSupercoercive φ) ∧ IsUniformlyConvexSubgrad φ p μ₁) := rfl
@[simp, grind =] theorem primalReferenceA10_iff {R φ : X → EReal} {p μ₁ : ℝ} :
    PrimalReferenceA10 R φ p μ₁ ↔ InGamma0 φ ∧ IsBanachEssentiallySmooth φ ∧
      IsBanachEssentiallyStrictlyConvex φ ∧ {x : X | (Sub(X) R x).Nonempty} ⊆
      interior {x : X | φ x ≠ ⊤} ∧ (IsSupercoercive R ∨ IsSupercoercive φ) ∧
      IsUniformlyConvexSubgrad φ p μ₁ := Iff.rfl
/-- Dual reference-function assumptions on `ψ : StrongDual ℝ Y → EReal` relative to `Hfs_conj`. -/
@[expose]
def DualReferenceA11 (Hfs_conj ψ : SD(Y) → EReal) (q μ₂ : ℝ) : Prop :=
  InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧ IsBanachEssentiallyStrictlyConvex ψ ∧
    {v : SD(Y) | (Sub(SD(Y)) Hfs_conj v).Nonempty} ⊆ interior {v : SD(Y) | ψ v ≠ ⊤} ∧
    (IsSupercoercive Hfs_conj ∨ IsSupercoercive ψ) ∧ IsUniformlyConvexSubgrad ψ q μ₂
theorem dualReferenceA11_def (Hfs_conj ψ : SD(Y) → EReal) (q μ₂ : ℝ) :
    DualReferenceA11 Hfs_conj ψ q μ₂ = (InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧
      IsBanachEssentiallyStrictlyConvex ψ ∧
      {v : SD(Y) | (Sub(SD(Y)) Hfs_conj v).Nonempty} ⊆ interior {v : SD(Y) | ψ v ≠ ⊤} ∧
      (IsSupercoercive Hfs_conj ∨ IsSupercoercive ψ) ∧ IsUniformlyConvexSubgrad ψ q μ₂) := rfl
@[simp, grind =] theorem dualReferenceA11_iff {Hfs_conj ψ : SD(Y) → EReal} {q μ₂ : ℝ} :
    DualReferenceA11 Hfs_conj ψ q μ₂ ↔ InGamma0 ψ ∧ IsBanachEssentiallySmooth ψ ∧
      IsBanachEssentiallyStrictlyConvex ψ ∧
      {v : SD(Y) | (Sub(SD(Y)) Hfs_conj v).Nonempty} ⊆ interior {v : SD(Y) | ψ v ≠ ⊤} ∧
      (IsSupercoercive Hfs_conj ∨ IsSupercoercive ψ) ∧ IsUniformlyConvexSubgrad ψ q μ₂ := Iff.rfl
/-- Unanchored dual subgradient noise bound in Banach spaces along a dual sequence `v`. -/
@[expose]
def SubdiffNoiseBoundBanach (Hf Hfs : Y → EReal) (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) :
    Prop := 0 < C ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
      ∃ ζ ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag, ∀ k : ℕ, (ζd - ζ) (vDag - v k) ≤ C * δ * ‖vDag - v k‖
theorem subdiffNoiseBoundBanach_def (Hf Hfs : Y → EReal) (vDag : SD(Y)) (v : ℕ → SD(Y))
    (C δ : ℝ) : SubdiffNoiseBoundBanach Hf Hfs vDag v C δ = (0 < C ∧
      ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag, ∃ ζ ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag,
        ∀ k : ℕ, (ζd - ζ) (vDag - v k) ≤ C * δ * ‖vDag - v k‖) := rfl
@[simp, grind =] theorem subdiffNoiseBoundBanach_iff {Hf Hfs : Y → EReal} {vDag : SD(Y)}
    {v : ℕ → SD(Y)} {C δ : ℝ} : SubdiffNoiseBoundBanach Hf Hfs vDag v C δ ↔ 0 < C ∧
      ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag, ∃ ζ ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag,
        ∀ k : ℕ, (ζd - ζ) (vDag - v k) ≤ C * δ * ‖vDag - v k‖ := Iff.rfl
/-- Anchored dual subgradient noise bound in Banach spaces pairing `Φ(K u†) ∈ ∂Hf^*(v†)` with
the noise bound at `ζ = Φ(K u†)`. -/
@[expose]
def AnchoredSubdiffNoiseBoundBanach (K : X →L[ℝ] Y) (Hf Hfs : Y → EReal) (uDag : X)
    (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) : Prop :=
  0 < C ∧ Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
    ∀ k : ℕ, (ζd - Φ(Y) (K uDag)) (vDag - v k) ≤ C * δ * ‖vDag - v k‖
theorem anchoredSubdiffNoiseBoundBanach_def (K : X →L[ℝ] Y) (Hf Hfs : Y → EReal) (uDag : X)
    (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) :
    AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag v C δ = (0 < C ∧
      Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
        ∀ k : ℕ, (ζd - Φ(Y) (K uDag)) (vDag - v k) ≤ C * δ * ‖vDag - v k‖) := rfl
@[simp, grind =] theorem anchoredSubdiffNoiseBoundBanach_iff {K : X →L[ℝ] Y} {Hf Hfs : Y → EReal}
    {uDag : X} {vDag : SD(Y)} {v : ℕ → SD(Y)} {C δ : ℝ} :
    AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag v C δ ↔ 0 < C ∧
      Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag ∧ ∃ ζd ∈ Sub(SD(Y)) (Conj(Y) Hfs) vDag,
        ∀ k : ℕ, (ζd - Φ(Y) (K uDag)) (vDag - v k) ≤ C * δ * ‖vDag - v k‖ := Iff.rfl
/-- An anchored Banach dual subgradient noise bound implies the unanchored bound. -/
theorem AnchoredSubdiffNoiseBoundBanach.toSubdiffNoiseBoundBanach {K : X →L[ℝ] Y}
    {Hf Hfs : Y → EReal} {uDag : X} {vDag : SD(Y)} {v : ℕ → SD(Y)} {C δ : ℝ}
    (h : AnchoredSubdiffNoiseBoundBanach K Hf Hfs uDag vDag v C δ) :
    SubdiffNoiseBoundBanach Hf Hfs vDag v C δ :=
  ⟨h.1, let ⟨ζd, hζd, hb⟩ := h.2.2; ⟨ζd, hζd, Φ(Y) (K uDag), h.2.1, hb⟩⟩
private lemma banach_fenchelConjugate_exactDataFidelity (f : Y) (v : SD(Y)) :
    Conj(Y) (exactDataFidelity f) v = ((v f : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le DP(Y) fun z ↦ ?_) ?_
  · rw [LinearMap.flip_apply, topDualPairing_apply]
    by_cases hz : z = f
    · subst hz; simp [exactDataFidelity_self]
    · simp [exactDataFidelity_of_ne hz]
  · simpa [LinearMap.flip_apply, topDualPairing_apply, exactDataFidelity_self] using
      TauCeti.sub_le_fenchelConjugate DP(Y) (exactDataFidelity f) f v
private lemma banach_subdifferential_fenchelConjugate_exactDataFidelity (f : Y) (v : SD(Y)) :
    Sub(SD(Y)) (Conj(Y) (exactDataFidelity f)) v = {Φ(Y) f} := by
  ext ζ; rw [show Conj(Y) (exactDataFidelity f) = fun z : SD(Y) ↦ ((z f : ℝ) : EReal) from
    funext (banach_fenchelConjugate_exactDataFidelity f), mem_subdifferential_coe_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun w ↦ ?_, fun h z ↦ ?_⟩
  · have h1 := h (v + w); have h2 := h (v - w)
    simp only [LinearMap.flip_apply, topDualPairing_apply, add_apply, sub_apply,
      add_sub_cancel_left, sub_sub_cancel_left, map_neg, LinearMap.neg_apply,
      NormedSpace.dual_def] at h1 h2 ⊢
    linarith
  · subst h; simp only [LinearMap.flip_apply, topDualPairing_apply,
      NormedSpace.dual_def, sub_apply]; linarith
/-- Banach-space Remark 1 (Section 3, L615–624): for `H_f = i_{\{f\}}` and `K u† = f`, literal
`(A7)` coincides with anchored `(A7')`. -/
theorem remark_particularCases_banach_A7 (K : X →L[ℝ] Y) (Hfs : Y → EReal) {f : Y} {uDag : X}
    (hKu : K uDag = f) (vDag : SD(Y)) (v : ℕ → SD(Y)) (C δ : ℝ) :
    SubdiffNoiseBoundBanach (exactDataFidelity f) Hfs vDag v C δ ↔
      AnchoredSubdiffNoiseBoundBanach K (exactDataFidelity f) Hfs uDag vDag v C δ := by
  simp only [subdiffNoiseBoundBanach_iff, anchoredSubdiffNoiseBoundBanach_iff,
    banach_subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff, hKu]
  exact ⟨fun ⟨hC, ζd, hζd, ζ, hζ, hb⟩ ↦ ⟨hC, trivial, ζd, hζd, fun k ↦ hζ ▸ hb k⟩,
    fun ⟨hC, _, ζd, hζd, hb⟩ ↦ ⟨hC, ζd, hζd, Φ(Y) f, rfl, hb⟩⟩
/-- Derivation of `SourceConditionBanach` and the dual optimality inclusion from Rockafellar's
qualification condition and first-order optimality at `u†`. -/
theorem sourceConditionBanach_of_A5 {K : X →L[ℝ] Y} {Hf : Y → EReal} {R : X → EReal} {G : X → ℝ}
    {p L : ℝ} (hHf : InGamma0 Hf) (hR : InGamma0 R) (hG : IsExpSmooth G p L)
    (hA5 : ∃ uBar : X, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal))
    (hHf_cont : ∃ x₀ : X, Hf (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ y in 𝓝 (K x₀), Hf y ≤ (M : EReal))
    {uDag : X} (hopt : (0 : SD(X)) ∈ Sub(X) (fun u ↦ Hf (K u) + (R u + (G u : EReal))) uDag) :
    ∃ vDag : SD(Y), SourceConditionBanach K R G uDag vDag ∧
      Φ(Y) (K uDag) ∈ Sub(SD(Y)) (Conj(Y) Hf) vDag := by
  have hRG_in := hR.add_of_exists_ne_top hG.inGamma0
    (let ⟨x₀, hx₀⟩ := hR.exists_ne_top; ⟨x₀, hx₀, EReal.coe_ne_top _⟩)
  obtain ⟨uBar, hHK, hR_u, M, hM⟩ := hA5; have hopt' := (TauCeti.subdifferential_add_eq
    (hHf.convex_epigraph.linear_preimage (K.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
    hRG_in.convex_epigraph (fun z ↦ hHf.ne_bot (K z)) hRG_in.ne_bot
    ⟨uBar, hHK, EReal.add_ne_top hR_u (EReal.coe_ne_top _), M, hM⟩ uDag) ▸ hopt
  obtain ⟨ξ, hξ, η, hη, hzero⟩ := Set.mem_add.mp hopt'
  have hneg : -ξ ∈ Sub(X) (fun u ↦ R u + (G u : EReal)) uDag := by
    rwa [show -ξ = η from (eq_neg_of_add_eq_zero_right hzero).symm]
  obtain ⟨x₀, hx₀_top, M', hM'⟩ := hHf_cont
  have h0_in : InGamma0 (fun _ : X ↦ (0 : EReal)) := VariationalAnalysis.inGamma0_const_zero
  have hξ_sum : ξ ∈ Sub(X) (fun z ↦ (0 : EReal) + Hf (K z)) uDag := by
    simpa only [zero_add] using hξ
  rw [TauCeti.subdifferential_add_comp_eq K h0_in.convex_epigraph hHf.convex_epigraph h0_in.ne_bot
    hHf.ne_bot ⟨x₀, EReal.coe_ne_top _, hx₀_top, M', hM'⟩ uDag, Set.mem_add] at hξ_sum
  obtain ⟨η₀, hη₀, _, ⟨vDag, hvDag, rfl⟩, hadd⟩ := hξ_sum
  have hη0_zero : η₀ = 0 := ContinuousLinearMap.ext fun v ↦ by
    have h1 := (mem_subdifferential_coe_iff DP(X) (fun _ : X ↦ (0 : ℝ))).mp hη₀ (uDag + v)
    have h2 := (mem_subdifferential_coe_iff DP(X) (fun _ : X ↦ (0 : ℝ))).mp hη₀ (uDag - v)
    simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, LinearMap.neg_apply,
      LinearMap.flip_apply, topDualPairing_apply, add_le_iff_nonpos_right] at h1 h2
    rw [zero_apply]; linarith
  rw [hη0_zero, zero_add] at hadd; subst hadd
  exact ⟨vDag, by rwa [sourceConditionBanach_iff, show precomp ℝ K vDag = vDag.comp K from rfl],
    banachDualInclusion K hHf hvDag⟩
end BanachAssumptions
section ConjugateImpossibility
private lemma exists_nat_gt_mul_rpow_pos {A C α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ M : ℕ, 1 ≤ M ∧ C < A * (M : ℝ) ^ α := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((max 1 ((C + 1) / A)) ^ (1 / α))
  have hM1 : (1 : ℝ) < M := (Real.one_le_rpow (le_max_left _ _) (div_pos one_pos hα).le).trans_lt hM
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM hα
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hr
  have h2 := mul_lt_mul_of_pos_left ((le_max_right 1 ((C + 1) / A)).trans_lt hr) hA
  rw [mul_div_cancel₀ _ hA.ne'] at h2
  exact ⟨M, by exact_mod_cast hM1.le, by linarith⟩
private lemma cast_mul_inv_rpow {M : ℕ} (hM : (0 : ℝ) < M) (r : ℝ) :
    (M : ℝ) * (M : ℝ)⁻¹ ^ r = (M : ℝ) ^ (1 - r) := by
  rw [Real.rpow_sub hM 1 r, Real.rpow_one, Real.inv_rpow hM.le, div_eq_mul_inv]
/-- No proper convex lsc functional with nonempty domain interior on a nontrivial Banach space
can be `(r, μ)`-uniformly convex for `0 < r < 2`. -/
theorem isUniformlyConvexSubgrad_lt_two_impossible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {χ : E → EReal} {r μ : ℝ}
    (hχ : InGamma0 χ) (hdom : (interior {x : E | χ x ≠ ⊤}).Nonempty)
    (hr0 : 0 < r) (hr2 : r < 2) : ¬ IsUniformlyConvexSubgrad χ r μ := by
  intro huc; have hμ : 0 < μ := huc.1; obtain ⟨x₀, hx₀⟩ := hdom
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨w, hw⟩ := exists_ne (0 : E); have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : E := (ε / (2 * ‖w‖)) • w
  have hv_norm : ‖v‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hw_pos.ne']
  have hv_pos : 0 < ‖v‖ := by linarith
  let A : ℝ := 2 * μ * ‖v‖ ^ r / r; have hA_pos : 0 < A := by positivity
  let C₀ : ℝ := (banachSubgrad χ (x₀ + v) - banachSubgrad χ x₀) v
  obtain ⟨M, hM_nat, hM_lt⟩ := exists_nat_gt_mul_rpow_pos (C := C₀) hA_pos (sub_pos.mpr hr2)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_nat
  let x : ℕ → E := fun i ↦ x₀ + ((i : ℝ) / (M : ℝ)) • v
  have hx_mem : ∀ i ≤ M, x i ∈ interior {x : E | χ x ≠ ⊤} := fun i hi ↦ hball <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg i.cast_nonneg hM_pos.le), hv_norm]
    nlinarith [(div_le_one hM_pos).mpr (Nat.cast_le.mpr hi)]
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range M) ↦ by
    have hξ := huc.symmBregmanDiv_ge
      (banachSubgrad_mem_subdifferential hχ (hx_mem (i + 1) (Finset.mem_range.mp hi)))
      (banachSubgrad_mem_subdifferential hχ (hx_mem i (Finset.mem_range.mp hi).le))
    have hstep : x (i + 1) - x i = (M : ℝ)⁻¹ • v := by
      dsimp only [x]; push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    rw [symmBregmanDiv_eq_pairing DP(E), LinearMap.flip_apply, topDualPairing_apply, hstep,
      map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (norm_nonneg v)] at hξ
    have hmul := mul_le_mul_of_nonneg_left hξ hM_pos.le
    rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul
    exact (le_of_eq_of_le (by rw [← cast_mul_inv_rpow hM_pos r]; ring) hmul :
      2 * μ / r * ‖v‖ ^ r * (M : ℝ) ^ (1 - r) ≤ _)
  simp only [sub_apply] at hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i ↦ banachSubgrad χ (x i) v), show x 0 = x₀ by simp [x],
    show x M = x₀ + v by simp [x, div_self hM_pos.ne']] at hsum
  have hsum_eq : A * (M : ℝ) ^ (2 - r) = (M : ℝ) * (2 * μ / r * ‖v‖ ^ r * (M : ℝ) ^ (1 - r)) := by
    rw [show (2 : ℝ) - r = 1 + (1 - r) by ring, Real.rpow_add hM_pos, Real.rpow_one]
    dsimp only [A]; ring
  dsimp only [C₀] at hM_lt; simp only [sub_apply] at hM_lt; linarith
/-- On a nontrivial complete normed space, `PrimalReferenceA10` cannot hold for `0 < p < 2`. -/
theorem primalReferenceA10_impossible_of_lt_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] {R φ : X → EReal} {p μ₁ : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) : ¬ PrimalReferenceA10 R φ p μ₁ := fun h ↦
  isUniformlyConvexSubgrad_lt_two_impossible h.1 h.2.1.1 hp0 hp2 h.2.2.2.2.2
/-- On the strong dual of a nontrivial normed space, `DualReferenceA11` cannot hold for
`0 < q < 2`. -/
theorem dualReferenceA11_impossible_of_lt_two {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Nontrivial Y] {Hfs_conj ψ : SD(Y) → EReal}
    {q μ₂ : ℝ} (hq0 : 0 < q) (hq2 : q < 2) : ¬ DualReferenceA11 Hfs_conj ψ q μ₂ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr hy)
  have : Nontrivial (SD(Y)) :=
    ⟨⟨ℓ, 0, fun h ↦ norm_ne_zero_iff.mpr hy (by simpa [h] using hℓ.symm)⟩⟩
  exact fun h ↦ isUniformlyConvexSubgrad_lt_two_impossible h.1 h.2.1.1 hq0 hq2 h.2.2.2.2.2
/-- Joint `PrimalReferenceA10` and `DualReferenceA11` with conjugate exponents `1 / p + 1 / q = 1`
is impossible for every `p ≠ 2` on nontrivial reflexive Banach spaces. -/
theorem primalReferenceA10_dualReferenceA11_impossible_of_ne_two {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    (hX_refl : Surjective Φ(X)) (_hY_refl : Surjective Φ(Y))
    {R φ : X → EReal} {Hfs_conj ψ : SD(Y) → EReal} {p q μ₁ μ₂ : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (hne : p ≠ 2)
    (hA10 : PrimalReferenceA10 R φ p μ₁) (hA11 : DualReferenceA11 Hfs_conj ψ q μ₂) : False := by
  have := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hX_refl
  rcases lt_or_gt_of_ne hne with hp2 | hp2
  · exact primalReferenceA10_impossible_of_lt_two (zero_lt_one.trans hp) hp2 hA10
  · have hq2 : q < 2 := (one_div_lt_one_div two_pos (zero_lt_one.trans hq)).mp <| by
      have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp2; linarith
    exact dualReferenceA11_impossible_of_lt_two (zero_lt_one.trans hq) hq2 hA11
/-- Any `(p, L)`-exponent-smooth convex functional with `2 < p` has constant Fréchet
derivative (i.e., is affine). -/
theorem isExpSmooth_gt_two_fderiv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {p L : ℝ} (hp : 2 < p) (hG : IsExpSmooth G p L) (u₁ u₂ : E) :
    fderiv ℝ G u₁ = fderiv ℝ G u₂ := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp; have hp1 : 0 < p - 1 := by linarith
  have hL : 0 ≤ L := hG.1; let v : E := u₁ - u₂
  have h_dir : (fderiv ℝ G u₁ - fderiv ℝ G u₂) v ≤ 0 := by
    by_contra hpos; push Not at hpos; set D : ℝ := (fderiv ℝ G u₁ - fderiv ℝ G u₂) v
    let B : ℝ := 2 * L / p * ‖v‖ ^ p
    obtain ⟨M, hM_nat, hM_lt⟩ := exists_nat_gt_mul_rpow_pos (C := B) hpos hp2
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_nat
    let x : ℕ → E := fun i ↦ u₂ + ((i : ℝ) / (M : ℝ)) • v
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) ↦ by
      have hbd := hG.symmBregmanDiv_fderiv_le (x (i + 1)) (x i)
      have hstep : x (i + 1) - x i = (M : ℝ)⁻¹ • v := by
        dsimp only [x]; push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [hstep, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
        Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (norm_nonneg v)] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd hM_pos.le
      rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul
      exact (hmul.trans_eq (by rw [← cast_mul_inv_rpow hM_pos p]; dsimp only [B]; ring) :
        _ ≤ B * (M : ℝ) ^ (1 - p))
    simp only [sub_apply] at hsum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun i ↦ fderiv ℝ G (x i) v), show x 0 = u₂ by simp [x],
      show x M = u₁ by simp [x, div_self hM_pos.ne', v]] at hsum
    have hsum_eq : (M : ℝ) * (B * (M : ℝ) ^ (1 - p)) = B * (M : ℝ) ^ (2 - p) := by
      rw [show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add hM_pos, Real.rpow_one]; ring
    have hmul_p := mul_le_mul_of_nonneg_right (hsum.trans_eq hsum_eq)
      (Real.rpow_nonneg hM_pos.le (p - 2))
    rw [mul_assoc, ← Real.rpow_add hM_pos, show (2 - p) + (p - 2) = 0 by ring, Real.rpow_zero,
      mul_one] at hmul_p; dsimp only [D] at hM_lt; simp only [sub_apply] at hM_lt; linarith
  have hD_nn : ∀ a b : E, 0 ≤ bregmanDivergence G a b := fun a b ↦ by
    have hb := bregmanDiv_nonneg_of_mem_subdifferential DP(E) (hG.fderiv_mem_subdifferential b)
      (EReal.coe_ne_top (G a))
    rwa [bregmanDiv_topDualPairing_eq_bregmanDivergence] at hb
  have h_breg_zero : bregmanDivergence G u₁ u₂ = 0 := by
    have hsum := symmBregmanDiv_fderiv_eq G u₁ u₂; linarith [hD_nn u₁ u₂, hD_nn u₂ u₁]
  have h_any : ∀ w : E, (fderiv ℝ G u₁ - fderiv ℝ G u₂) w ≤ 0 := fun w ↦ by
    by_contra hpos; push Not at hpos; set d := (fderiv ℝ G u₁ - fderiv ℝ G u₂) w
    let K₀ : ℝ := L / p * ‖w‖ ^ p
    obtain ⟨M, hM_nat, hM_lt⟩ := exists_nat_gt_mul_rpow_pos (C := K₀) hpos hp1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_nat; let t : ℝ := (M : ℝ)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hM_pos
    have hid : bregmanDivergence G (u₁ - t • w) u₂ =
        bregmanDivergence G u₁ u₂ + bregmanDivergence G (u₁ - t • w) u₁ - t * d := by
      simp only [bregmanDivergence_def, d, sub_apply,
        show u₁ - t • w - u₂ = (u₁ - u₂) - t • w by abel,
        show u₁ - t • w - u₁ = -(t • w) by abel, map_sub, map_neg, map_smul, smul_eq_mul]; ring
    have hbd := hG.bregmanDivergence_le (u₁ - t • w) u₁
    rw [show u₁ - t • w - u₁ = -(t • w) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le, Real.mul_rpow ht_pos.le (norm_nonneg w)] at hbd
    have h_td : t * d ≤ K₀ * t ^ p := by linarith [hD_nn (u₁ - t • w) u₂]
    have h_d_le : d * (M : ℝ) ^ (p - 1) ≤ K₀ := by
      have hmul := mul_le_mul_of_nonneg_left h_td hM_pos.le
      rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul
      refine (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hM_pos.le _)).trans_eq ?_
      dsimp only [t]; rw [show (M : ℝ) * (K₀ * (M : ℝ)⁻¹ ^ p) * (M : ℝ) ^ (p - 1) =
          K₀ * (((M : ℝ) * (M : ℝ)⁻¹ ^ p) * (M : ℝ) ^ (p - 1)) by ring,
        cast_mul_inv_rpow hM_pos p, ← Real.rpow_add hM_pos, show (1 - p) + (p - 1) = 0 by ring,
        Real.rpow_zero, mul_one]
    linarith
  ext w; have h1 := h_any w; have h2 := h_any (-w)
  rw [map_neg] at h2; simp only [sub_apply] at h1 h2; linarith
end ConjugateImpossibility
end Papers.arxiv_2608_27106
