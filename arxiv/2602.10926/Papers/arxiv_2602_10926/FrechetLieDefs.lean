module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.Calculus.BastianiCalculus
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Geometry.Lie.FrechetManifold
public import Papers.arxiv_2602_10926.BastianiCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Exponential-Type Groups, Omori $C^1$-Curves, and Regular Fréchet Lie Groups

This module formalizes Section 6.3 (*Regular Fréchet Lie Groups*) of Chapter 6 of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms, building on
`PaperLib.Geometry.Lie.FrechetManifold` (`FrechetLie.IsSmoothFrechetManifold`,
`FrechetLie.IsSmooth`, `FrechetLie.IsFrechetLieGroup`) and
`PaperLib.Analysis.Calculus.BastianiCalculus` (`BastianiDiff.ContDiff`).

## Main declarations

- `Papers.«arxiv-2602.10926».IsExponentialTypeGroup`,
  `Papers.«arxiv-2602.10926».isExponentialTypeGroup_multiplicative`: topological groups of
  exponential type (Omori 1997, Def. 3.1) and the Fréchet vector-group witness.
- `Papers.«arxiv-2602.10926».HasOmoriDerivAt`, `Papers.«arxiv-2602.10926».omoriDeriv`,
  `Papers.«arxiv-2602.10926».IsOmoriC1Curve`, `Papers.«arxiv-2602.10926».omoriC1Space`:
  Omori curve differentiability and $C^1(G, \mathfrak{g})$ (Definition 91).
- `Papers.«arxiv-2602.10926».chartedSpaceOfGlobalHomeomorph`,
  `Papers.«arxiv-2602.10926».isSmoothFrechetManifold_ofGlobalHomeomorph`,
  `Papers.«arxiv-2602.10926».isSmooth_ofGlobalHomeomorph_iff`,
  `Papers.«arxiv-2602.10926».isSmooth_prod_ofGlobalHomeomorph_iff`,
  `Papers.«arxiv-2602.10926».IsFrechetC1Curve`,
  `Papers.«arxiv-2602.10926».IsFrechetLieGroup`,
  `Papers.«arxiv-2602.10926».IsRegularFrechetLieGroup`,
  `Papers.«arxiv-2602.10926».isFrechetLieGroup_multiplicative`,
  `Papers.«arxiv-2602.10926».isRegularFrechetLieGroup_multiplicative`,
  `Papers.«arxiv-2602.10926».isRegularFrechetLieGroup_multiplicative_natSeq`: global-chart
  Fréchet manifolds, (regular) Fréchet Lie groups (Definition 92), and the
  infinite-dimensional sequence-space witness `Multiplicative (ℕ → ℝ)`.

## Source correspondence

Chapter 6, Section 6.3, lines 3265–3377 of `arXiv:2602.10926v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter Set Topology
open scoped PiCountable Uniformity

universe u v w

/-! ### 1. Topological Groups of Exponential Type -/

section ExponentialTypeGroup

/-- **Topological Group of Exponential Type** (Omori 1997, Def. 3.1): a metric topological group
`G` paired with a complete Hausdorff locally convex real topological vector space `𝔤` via a
continuous exponential map `expMap : 𝔤 → G` and continuous adjoint action `Ad : G → 𝔤 → 𝔤`. -/
@[mk_iff]
structure IsExponentialTypeGroup (G 𝔤 : Type*)
    [MetricSpace G] [Group G] [IsTopologicalGroup G]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [UniformSpace 𝔤] [IsUniformAddGroup 𝔤]
    [ContinuousSMul ℝ 𝔤] [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    (expMap : 𝔤 → G) (Ad : G → 𝔤 → 𝔤) : Prop where
  /-- Continuity of `expMap : 𝔤 → G`. -/
  continuous_exp : Continuous expMap
  /-- Joint continuity of `(h, X) ↦ Ad h X`. -/
  continuous_Ad : Continuous (fun p : G × 𝔤 ↦ Ad p.1 p.2)
  /-- `expMap 0 = 1`. -/
  exp_zero : expMap 0 = 1
  /-- One-parameter subgroup homomorphism law for `expMap`. -/
  exp_add_smul : ∀ (X : 𝔤) (s t : ℝ), expMap ((s + t) • X) = expMap (s • X) * expMap (t • X)
  /-- Two vectors in `𝔤` are equal iff their generated one-parameter subgroups agree everywhere. -/
  eq_iff_forall_exp_smul_eq : ∀ X Y : 𝔤, X = Y ↔ ∀ s : ℝ, expMap (s • X) = expMap (s • Y)
  /-- Sequential convergence in `𝔤` iff uniform convergence of one-parameter subgroups on `[a, b]`.
  -/
  tendsto_iff_tendstoUniformlyOn_exp :
    ∀ (u : ℕ → 𝔤) (X : 𝔤), Tendsto u atTop (𝓝 X) ↔ ∀ a b : ℝ, a < b →
      TendstoUniformlyOn (fun k s ↦ expMap (s • u k)) (fun s ↦ expMap (s • X)) atTop (Set.Icc a b)
  /-- Equivariance of `expMap` under conjugation in `G` and `Ad`. -/
  conj_exp_smul : ∀ (s : ℝ) (h : G) (X : 𝔤), h * expMap (s • X) * h⁻¹ = expMap (s • Ad h X)

/-- Definitional characterization of `IsExponentialTypeGroup`. -/
theorem isExponentialTypeGroup_def (G 𝔤 : Type*)
    [MetricSpace G] [Group G] [IsTopologicalGroup G]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [UniformSpace 𝔤] [IsUniformAddGroup 𝔤]
    [ContinuousSMul ℝ 𝔤] [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    (expMap : 𝔤 → G) (Ad : G → 𝔤 → 𝔤) :
    IsExponentialTypeGroup G 𝔤 expMap Ad ↔
      Continuous expMap ∧ Continuous (fun p : G × 𝔤 ↦ Ad p.1 p.2) ∧ expMap 0 = 1 ∧
      (∀ (X : 𝔤) (s t : ℝ), expMap ((s + t) • X) = expMap (s • X) * expMap (t • X)) ∧
      (∀ X Y : 𝔤, X = Y ↔ ∀ s : ℝ, expMap (s • X) = expMap (s • Y)) ∧
      (∀ (u : ℕ → 𝔤) (X : 𝔤), Tendsto u atTop (𝓝 X) ↔ ∀ a b : ℝ, a < b →
        TendstoUniformlyOn (fun k s ↦ expMap (s • u k)) (fun s ↦ expMap (s • X))
          atTop (Set.Icc a b)) ∧
      (∀ (s : ℝ) (h : G) (X : 𝔤), h * expMap (s • X) * h⁻¹ = expMap (s • Ad h X)) :=
  isExponentialTypeGroup_iff G 𝔤 expMap Ad

/-- Inverse of `expMap (s • X)` in an exponential-type group equals `expMap ((-s) • X)`. -/
theorem IsExponentialTypeGroup.exp_smul_inv {G 𝔤 : Type*}
    [MetricSpace G] [Group G] [IsTopologicalGroup G]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [UniformSpace 𝔤] [IsUniformAddGroup 𝔤]
    [ContinuousSMul ℝ 𝔤] [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    {expMap : 𝔤 → G} {Ad : G → 𝔤 → 𝔤}
    (hexp : IsExponentialTypeGroup G 𝔤 expMap Ad) (X : 𝔤) (s : ℝ) :
    (expMap (s • X))⁻¹ = expMap ((-s) • X) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← hexp.exp_add_smul, add_neg_cancel, zero_smul, hexp.exp_zero]

/-- Natural-number power of `expMap (s • X)` in an exponential-type group. -/
theorem IsExponentialTypeGroup.exp_smul_pow {G 𝔤 : Type*}
    [MetricSpace G] [Group G] [IsTopologicalGroup G]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [UniformSpace 𝔤] [IsUniformAddGroup 𝔤]
    [ContinuousSMul ℝ 𝔤] [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    {expMap : 𝔤 → G} {Ad : G → 𝔤 → 𝔤}
    (hexp : IsExponentialTypeGroup G 𝔤 expMap Ad) (X : 𝔤) (s : ℝ) (m : ℕ) :
    (expMap (s • X)) ^ m = expMap (((m : ℝ) * s) • X) := by
  induction m with
  | zero => simp [hexp.exp_zero]
  | succ m ih => rw [pow_succ, ih, ← hexp.exp_add_smul]; congr 2; push_cast; ring

/-- Uniform convergence on `Multiplicative E` expressed in terms of neighborhoods of `0 : E`. -/
private theorem tendstoUniformlyOn_multiplicative_iff {E ι α : Type*}
    [AddCommGroup E] [us : UniformSpace E] [IsUniformAddGroup E]
    {F : ι → α → Multiplicative E} {f : α → Multiplicative E} {l : Filter ι} {s : Set α} :
    TendstoUniformlyOn F f l s ↔
      ∀ V ∈ 𝓝 (0 : E), ∀ᶠ i in l, ∀ a ∈ s,
        Multiplicative.toAdd (F i a) - Multiplicative.toAdd (f a) ∈ V := by
  have hu : IsTopologicalAddGroup.rightUniformSpace E = us := by
    ext : 1; rw [@IsRightUniformAddGroup.uniformity_eq E us _ _]; rfl
  constructor
  · intro h
    exact (IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ l s hu).mp
      (uniformContinuous_toAdd.comp_tendstoUniformlyOn h)
  · intro h
    simpa only [Function.comp_def, ofAdd_toAdd] using
      uniformContinuous_ofAdd.comp_tendstoUniformlyOn
        ((IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ l s hu).mpr h)

/-- **Abelian Fréchet Exponential-Type Group Witness**: `(Multiplicative E, E)` with
`expMap = Multiplicative.ofAdd` and trivial `Ad` is a topological group of exponential type. -/
theorem isExponentialTypeGroup_multiplicative (E : Type*)
    [AddCommGroup E] [Module ℝ E] [MetricSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] :
    IsExponentialTypeGroup (Multiplicative E) E Multiplicative.ofAdd (fun _ X ↦ X) where
  continuous_exp := continuous_ofAdd
  continuous_Ad := continuous_snd
  exp_zero := by rfl
  exp_add_smul X s t := by rw [add_smul, ofAdd_add]
  eq_iff_forall_exp_smul_eq X Y := by
    refine ⟨by rintro rfl _; rfl, fun h ↦ ?_⟩
    simpa only [toAdd_ofAdd, one_smul] using
      congrArg (Multiplicative.toAdd : Multiplicative E → E) (h 1)
  tendsto_iff_tendstoUniformlyOn_exp u X := by
    constructor
    · intro hu a b _
      refine tendstoUniformlyOn_multiplicative_iff.mpr fun V hV ↦ ?_
      have hcov : ∀ s : ℝ, ∃ δ > (0 : ℝ), ∃ W ∈ 𝓝 (0 : E),
          ∀ s' : ℝ, |s' - s| < δ → ∀ z ∈ W, s' • z ∈ V := fun s ↦ by
        have hmem : (fun p : ℝ × E ↦ p.1 • p.2) ⁻¹' V ∈ 𝓝 (s, (0 : E)) :=
          continuous_smul.continuousAt (by simpa using hV)
        rw [nhds_prod_eq] at hmem
        obtain ⟨A, hA, W, hW, hAW⟩ := Filter.mem_prod_iff.mp hmem
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hA
        refine ⟨δ, hδ, W, hW, fun s' hs' z hz ↦ ?_⟩
        exact hAW (show (s', z) ∈ A ×ˢ W from
          ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs'), hz⟩)
      choose δ hδ W hW hspec using hcov
      obtain ⟨J, _, hJ_cov⟩ :=
        isCompact_Icc.elim_nhds_subcover (fun s ↦ Metric.ball s (δ s))
          (fun s _ ↦ Metric.ball_mem_nhds s (hδ s))
      have hinter : (⋂ s ∈ J, W s) ∈ 𝓝 (0 : E) :=
        (Finset.iInter_mem_sets J).mpr fun s _ ↦ hW s
      have h0 : Tendsto (fun k ↦ u k - X) atTop (𝓝 0) := sub_self X ▸ hu.sub_const X
      filter_upwards [h0 hinter] with k hk s hs
      obtain ⟨s₀, hs₀J, hs_ball⟩ := Set.mem_iUnion₂.mp (hJ_cov hs)
      simpa only [toAdd_ofAdd, smul_sub] using
        hspec s₀ s (by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball) (u k - X)
          (Set.mem_iInter₂.mp hk s₀ hs₀J)
    · intro hunif
      have h01 := (hunif 0 1 zero_lt_one).tendsto_at (Set.right_mem_Icc.mpr zero_le_one)
      simpa only [Function.comp_def, toAdd_ofAdd, one_smul] using
        continuous_toAdd.continuousAt.tendsto.comp h01
  conj_exp_smul s h X := by
    change Multiplicative.ofAdd (Multiplicative.toAdd h + s • X + (-Multiplicative.toAdd h)) =
      Multiplicative.ofAdd (s • X)
    congr 1; abel

end ExponentialTypeGroup

/-! ### 2. Omori Differentiability of Curves and $C^1(G, \mathfrak{g})$ -/

section OmoriC1

/-- **Omori Curve Differentiability**: `(c (t₀ + s / (n + 1)) * (c t₀)⁻¹) ^ (n + 1)` converges
uniformly on every compact interval `[a, b]` (`a < b`) to `s ↦ expMap (s • v)`. -/
@[nolint defsWithUnderscore]
def HasOmoriDerivAt {G 𝔤 : Type*} [UniformSpace G] [Group G] [SMul ℝ 𝔤]
    (expMap : 𝔤 → G) (c : ℝ → G) (v : 𝔤) (t₀ : ℝ) : Prop :=
  Continuous c ∧ ∀ a b : ℝ, a < b →
    TendstoUniformlyOn
      (fun (n : ℕ) (s : ℝ) ↦ (c (t₀ + s / ((n + 1 : ℕ) : ℝ)) * (c t₀)⁻¹) ^ (n + 1))
      (fun s : ℝ ↦ expMap (s • v)) atTop (Set.Icc a b)

/-- Definitional expansion of `HasOmoriDerivAt`. -/
theorem hasOmoriDerivAt_def {G 𝔤 : Type*} [UniformSpace G] [Group G] [SMul ℝ 𝔤]
    (expMap : 𝔤 → G) (c : ℝ → G) (v : 𝔤) (t₀ : ℝ) :
    HasOmoriDerivAt expMap c v t₀ =
      (Continuous c ∧ ∀ a b : ℝ, a < b →
        TendstoUniformlyOn
          (fun (n : ℕ) (s : ℝ) ↦ (c (t₀ + s / ((n + 1 : ℕ) : ℝ)) * (c t₀)⁻¹) ^ (n + 1))
          (fun s : ℝ ↦ expMap (s • v)) atTop (Set.Icc a b)) := by rfl

@[simp, grind =]
theorem hasOmoriDerivAt_iff {G 𝔤 : Type*} [UniformSpace G] [Group G] [SMul ℝ 𝔤]
    {expMap : 𝔤 → G} {c : ℝ → G} {v : 𝔤} {t₀ : ℝ} :
    HasOmoriDerivAt expMap c v t₀ ↔
      Continuous c ∧ ∀ a b : ℝ, a < b →
        TendstoUniformlyOn
          (fun (n : ℕ) (s : ℝ) ↦ (c (t₀ + s / ((n + 1 : ℕ) : ℝ)) * (c t₀)⁻¹) ^ (n + 1))
          (fun s : ℝ ↦ expMap (s • v)) atTop (Set.Icc a b) := by exact Iff.rfl

/-- Selected Omori derivative $\dot{c}(t_0) \in \mathfrak{g}$ of a curve `c : ℝ → G` at `t₀ : ℝ`.
-/
@[nolint defsWithUnderscore]
noncomputable def omoriDeriv {G 𝔤 : Type*} [UniformSpace G] [Group G] [Zero 𝔤] [SMul ℝ 𝔤]
    (expMap : 𝔤 → G) (c : ℝ → G) (t₀ : ℝ) : 𝔤 := by
  classical exact if h : ∃ v : 𝔤, HasOmoriDerivAt expMap c v t₀ then h.choose else 0

/-- Definitional formula for `omoriDeriv`. -/
theorem omoriDeriv_def {G 𝔤 : Type*} [UniformSpace G] [Group G] [Zero 𝔤] [SMul ℝ 𝔤]
    (expMap : 𝔤 → G) (c : ℝ → G) (t₀ : ℝ) :
    omoriDeriv expMap c t₀ =
      by classical exact if h : ∃ v : 𝔤, HasOmoriDerivAt expMap c v t₀ then h.choose else 0 :=
        by rfl

/-- A curve `c : ℝ → G` is an Omori $C^1$-curve if it admits a continuous Omori derivative. -/
@[nolint defsWithUnderscore]
def IsOmoriC1Curve {G 𝔤 : Type*} [UniformSpace G] [Group G] [TopologicalSpace 𝔤] [SMul ℝ 𝔤]
    (expMap : 𝔤 → G) (c : ℝ → G) : Prop :=
  ∃ X : ℝ → 𝔤, Continuous X ∧ ∀ t₀ : ℝ, HasOmoriDerivAt expMap c (X t₀) t₀

/-- Definitional expansion of `IsOmoriC1Curve`. -/
theorem isOmoriC1Curve_def {G 𝔤 : Type*} [UniformSpace G] [Group G] [TopologicalSpace 𝔤]
    [SMul ℝ 𝔤] (expMap : 𝔤 → G) (c : ℝ → G) :
    IsOmoriC1Curve expMap c =
      ∃ X : ℝ → 𝔤, Continuous X ∧ ∀ t₀ : ℝ, HasOmoriDerivAt expMap c (X t₀) t₀ := by rfl

@[simp, grind =]
theorem isOmoriC1Curve_iff {G 𝔤 : Type*} [UniformSpace G] [Group G] [TopologicalSpace 𝔤]
    [SMul ℝ 𝔤] {expMap : 𝔤 → G} {c : ℝ → G} :
    IsOmoriC1Curve expMap c ↔
      ∃ X : ℝ → 𝔤, Continuous X ∧ ∀ t₀ : ℝ, HasOmoriDerivAt expMap c (X t₀) t₀ := by exact Iff.rfl

/-- The set $C^1(G, \mathfrak{g})$ of all Omori $C^1$-curves in `G`. -/
@[nolint defsWithUnderscore]
def omoriC1Space {G 𝔤 : Type*} [UniformSpace G] [Group G] [TopologicalSpace 𝔤] [SMul ℝ 𝔤]
    (expMap : 𝔤 → G) : Set (ℝ → G) := {c | IsOmoriC1Curve expMap c}

/-- Definitional expansion of `omoriC1Space`. -/
theorem omoriC1Space_def {G 𝔤 : Type*} [UniformSpace G] [Group G] [TopologicalSpace 𝔤]
    [SMul ℝ 𝔤] (expMap : 𝔤 → G) : omoriC1Space expMap = {c | IsOmoriC1Curve expMap c} := by rfl

@[simp, grind =]
theorem mem_omoriC1Space_iff {G 𝔤 : Type*} [UniformSpace G] [Group G] [TopologicalSpace 𝔤]
    [SMul ℝ 𝔤] {expMap : 𝔤 → G} {c : ℝ → G} :
    c ∈ omoriC1Space expMap ↔ IsOmoriC1Curve expMap c := by exact Iff.rfl

section ExpTypeOmori

variable {G 𝔤 : Type*} [MetricSpace G] [Group G] [IsTopologicalGroup G]
  [AddCommGroup 𝔤] [Module ℝ 𝔤] [UniformSpace 𝔤] [IsUniformAddGroup 𝔤]
  [ContinuousSMul ℝ 𝔤] [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
  {expMap : 𝔤 → G} {Ad : G → 𝔤 → 𝔤}

/-- Uniqueness of the Omori derivative in any topological group of exponential type. -/
theorem HasOmoriDerivAt.unique (hexp : IsExponentialTypeGroup G 𝔤 expMap Ad)
    {c : ℝ → G} {v₁ v₂ : 𝔤} {t₀ : ℝ}
    (h₁ : HasOmoriDerivAt expMap c v₁ t₀) (h₂ : HasOmoriDerivAt expMap c v₂ t₀) : v₁ = v₂ := by
  rw [hexp.eq_iff_forall_exp_smul_eq]; intro s
  have hs_lt : s < s + 1 := lt_add_one s
  have hs_mem : s ∈ Set.Icc s (s + 1) := Set.left_mem_Icc.mpr hs_lt.le
  exact tendsto_nhds_unique ((h₁.2 s (s + 1) hs_lt).tendsto_at hs_mem)
    ((h₂.2 s (s + 1) hs_lt).tendsto_at hs_mem)

/-- `omoriDeriv` evaluates to `v` whenever `HasOmoriDerivAt expMap c v t₀` holds. -/
theorem HasOmoriDerivAt.omoriDeriv_eq (hexp : IsExponentialTypeGroup G 𝔤 expMap Ad)
    {c : ℝ → G} {v : 𝔤} {t₀ : ℝ} (h : HasOmoriDerivAt expMap c v t₀) :
    omoriDeriv expMap c t₀ = v := by
  classical rw [omoriDeriv_def]; split_ifs with hex
  · exact hex.choose_spec.unique hexp h
  · exact (hex ⟨v, h⟩).elim

/-- In any exponential-type group, `t ↦ expMap (t • u)` has Omori derivative `u` everywhere. -/
theorem IsExponentialTypeGroup.hasOmoriDerivAt_exp_smul
    (hexp : IsExponentialTypeGroup G 𝔤 expMap Ad) (u : 𝔤) (t₀ : ℝ) :
    HasOmoriDerivAt expMap (fun t : ℝ ↦ expMap (t • u)) u t₀ := by
  refine ⟨hexp.continuous_exp.comp (continuous_id.smul continuous_const), fun a b _ ↦ ?_⟩
  have hconst : (fun (n : ℕ) (s : ℝ) ↦
        (expMap ((t₀ + s / ((n + 1 : ℕ) : ℝ)) • u) * (expMap (t₀ • u))⁻¹) ^ (n + 1)) =
      fun _ s ↦ expMap (s • u) := by
    ext n s; have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hexp.exp_smul_inv, ← hexp.exp_add_smul, add_right_comm, add_neg_cancel, zero_add,
      hexp.exp_smul_pow, mul_div_cancel₀ _ hne]
  rw [hconst]; exact fun _ hU ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hU

/-- `t ↦ expMap (t • u)` lies in `omoriC1Space expMap`. -/
theorem IsExponentialTypeGroup.exp_smul_mem_omoriC1Space
    (hexp : IsExponentialTypeGroup G 𝔤 expMap Ad) (u : 𝔤) :
    (fun t : ℝ ↦ expMap (t • u)) ∈ omoriC1Space expMap :=
  ⟨fun _ ↦ u, continuous_const, hexp.hasOmoriDerivAt_exp_smul u⟩

end ExpTypeOmori

end OmoriC1

/-! ### 3. Smooth Fréchet Manifolds and Regular Fréchet Lie Groups -/

section FrechetLieGroup

/-- Canonical homeomorphism `Multiplicative E ≃ₜ E` given by `Multiplicative.toAdd`. -/
@[expose, nolint defsWithUnderscore]
def multiplicativeToAddHomeomorph (E : Type*) [TopologicalSpace E] :
    Multiplicative E ≃ₜ E where
  toEquiv := Multiplicative.toAdd
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

@[simp, grind =]
theorem multiplicativeToAddHomeomorph_apply {E : Type*} [TopologicalSpace E]
    (x : Multiplicative E) : multiplicativeToAddHomeomorph E x = Multiplicative.toAdd x := by rfl

@[simp, grind =]
theorem multiplicativeToAddHomeomorph_symm_apply {E : Type*} [TopologicalSpace E] (x : E) :
    (multiplicativeToAddHomeomorph E).symm x = Multiplicative.ofAdd x := by rfl

/-- Canonical single-chart `ChartedSpace F M` induced by a global homeomorphism `h : M ≃ₜ F`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def chartedSpaceOfGlobalHomeomorph {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]
    (h : M ≃ₜ F) : ChartedSpace F M :=
  h.toOpenPartialHomeomorph.singletonChartedSpace rfl

theorem chartedSpaceOfGlobalHomeomorph_chartAt {F M : Type*} [TopologicalSpace F]
    [TopologicalSpace M] (h : M ≃ₜ F) (x : M) :
    @chartAt F _ M _ (chartedSpaceOfGlobalHomeomorph h) x = h.toOpenPartialHomeomorph :=
  by rfl

theorem chartedSpaceOfGlobalHomeomorph_atlas {F M : Type*} [TopologicalSpace F]
    [TopologicalSpace M] (h : M ≃ₜ F) :
    @atlas F _ M _ (chartedSpaceOfGlobalHomeomorph h) = {h.toOpenPartialHomeomorph} :=
  by rfl

/-- Every global homeomorphism `h : M ≃ₜ F` into a real Fréchet space `F` induces a smooth
Fréchet manifold structure `FrechetLie.IsSmoothFrechetManifold F M`. -/
theorem isSmoothFrechetManifold_ofGlobalHomeomorph {F M : Type*}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    [TopologicalSpace M] (h : M ≃ₜ F) :
    @FrechetLie.IsSmoothFrechetManifold F _ _ _ hF M _ (chartedSpaceOfGlobalHomeomorph h) := by
  have := hF.isUniformAddGroup
  let _ : ChartedSpace F M := chartedSpaceOfGlobalHomeomorph h
  refine ⟨⟨fun {e e'} he he' ↦ ?_⟩⟩
  change e ∈ ({h.toOpenPartialHomeomorph} : Set _) at he
  change e' ∈ ({h.toOpenPartialHomeomorph} : Set _) at he'
  rw [Set.mem_singleton_iff] at he he'; subst e e'
  rw [FrechetLie.mem_bastianiSmoothGroupoid_iff]
  have heq_id : (h.toOpenPartialHomeomorph.symm.trans h.toOpenPartialHomeomorph : F → F) = id :=
    funext fun x ↦ h.apply_symm_apply x
  have hsymm_id :
      ((h.toOpenPartialHomeomorph.symm.trans h.toOpenPartialHomeomorph).symm : F → F) = id :=
    funext fun x ↦ h.apply_symm_apply x
  simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
    preimage_univ, inter_self]
  rw [heq_id, hsymm_id]
  exact ⟨BastianiDiff.ContDiff.id.contDiffOn, BastianiDiff.ContDiff.id.contDiffOn⟩

/-- Characterization of `FrechetLie.IsSmooth` between two globally charted manifolds. -/
theorem isSmooth_ofGlobalHomeomorph_iff {F₁ F₂ M₁ M₂ : Type*}
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [IsTopologicalAddGroup F₁]
    [ContinuousSMul ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂]
    [TopologicalSpace M₁] [TopologicalSpace M₂] (h₁ : M₁ ≃ₜ F₁) (h₂ : M₂ ≃ₜ F₂) {f : M₁ → M₂} :
    @FrechetLie.IsSmooth F₁ _ _ _ F₂ _ _ _ _ M₁ M₂ _
        (chartedSpaceOfGlobalHomeomorph h₁) _ (chartedSpaceOfGlobalHomeomorph h₂) f ↔
      BastianiDiff.ContDiff ⊤ (h₂ ∘ f ∘ h₁.symm) := by
  let _ : ChartedSpace F₁ M₁ := chartedSpaceOfGlobalHomeomorph h₁
  let _ : ChartedSpace F₂ M₂ := chartedSpaceOfGlobalHomeomorph h₂
  rw [← FrechetLie.isSmooth_vectorSpace_iff]
  constructor
  · intro hf
    rw [FrechetLie.isSmooth_iff]
    intro y
    obtain ⟨hf_cont, U, hU_open, hyU, _, hU_cd⟩ := FrechetLie.isSmooth_iff.mp hf (h₁.symm y)
    have hcont_at : ContinuousAt (h₂ ∘ f ∘ h₁.symm) y :=
      h₂.continuous.continuousAt.comp (hf_cont.comp h₁.symm.continuous.continuousAt)
    have hV_open : IsOpen (h₁ '' U) := h₁.isOpenMap U hU_open
    have hyV : y ∈ h₁ '' U := ⟨h₁.symm y, hyU, h₁.apply_symm_apply y⟩
    refine ⟨hcont_at, h₁ '' U, hV_open, hyV, by simp, ?_⟩
    simpa [chartAt_self_eq] using hU_cd
  · intro hg
    rw [FrechetLie.isSmooth_iff]
    intro x
    have hcont_at : ContinuousAt f x := by
      have hc : ContinuousAt (h₂.symm ∘ (h₂ ∘ f ∘ h₁.symm) ∘ h₁) x :=
        h₂.symm.continuous.continuousAt.comp
          ((FrechetLie.isSmooth_iff.mp hg (h₁ x)).1.comp h₁.continuous.continuousAt)
      have heq : h₂.symm ∘ (h₂ ∘ f ∘ h₁.symm) ∘ h₁ = f :=
        funext fun z ↦ by simp [Function.comp_apply]
      rw [← heq]; exact hc
    refine ⟨hcont_at, Set.univ, isOpen_univ, trivial, by simp, ?_⟩
    have himg : (chartAt F₁ x) '' (Set.univ : Set M₁) = Set.univ := by
      change h₁ '' Set.univ = Set.univ
      rw [Set.image_univ]
      exact h₁.surjective.range_eq
    rw [himg]
    have hcd_univ := FrechetLie.isSmooth_vectorSpace_iff.mp hg
    exact BastianiDiff.contDiff_iff_contDiffOn_univ.mp hcd_univ

/-- Characterization of `FrechetLie.IsSmooth` on `prodChartedSpaceDirect` for a globally charted
manifold `chartedSpaceOfGlobalHomeomorph h`. -/
theorem isSmooth_prod_ofGlobalHomeomorph_iff {F M : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [TopologicalSpace M] (h : M ≃ₜ F) {f : M × M → M} :
    @FrechetLie.IsSmooth (F × F) _ _ _ F _ _ _ _ (M × M) M _
        (@FrechetLie.prodChartedSpaceDirect F _ F _ M M _
          (chartedSpaceOfGlobalHomeomorph h) _ (chartedSpaceOfGlobalHomeomorph h))
        _ (chartedSpaceOfGlobalHomeomorph h) f ↔
      BastianiDiff.ContDiff ⊤ (fun q : F × F ↦ h (f (h.symm q.1, h.symm q.2))) := by
  let _ : ChartedSpace F M := chartedSpaceOfGlobalHomeomorph h
  let _ : ChartedSpace (F × F) (M × M) := FrechetLie.prodChartedSpaceDirect (E := F) (F := F) M M
  rw [← FrechetLie.isSmooth_vectorSpace_iff]
  let hprod : M × M ≃ₜ F × F := h.prodCongr h
  constructor
  · intro hf
    rw [FrechetLie.isSmooth_iff]
    intro q
    obtain ⟨hf_cont, U, hU_open, hqU, _, hU_cd⟩ := FrechetLie.isSmooth_iff.mp hf (hprod.symm q)
    have hcont_at : ContinuousAt (fun z : F × F ↦ h (f (h.symm z.1, h.symm z.2))) q :=
      h.continuous.continuousAt.comp (hf_cont.comp hprod.symm.continuous.continuousAt)
    have hV_open : IsOpen (hprod '' U) := hprod.isOpenMap U hU_open
    have hqV : q ∈ hprod '' U := ⟨hprod.symm q, hqU, hprod.apply_symm_apply q⟩
    have himg_eq : (chartAt (F × F) (hprod.symm q)) '' U = hprod '' U := by
      simp only [FrechetLie.prodChartedSpaceDirect_chartAt]
      ext z; constructor
      · rintro ⟨p, hpU, rfl⟩; exact ⟨p, hpU, rfl⟩
      · rintro ⟨p, hpU, rfl⟩; exact ⟨p, hpU, rfl⟩
    refine ⟨hcont_at, hprod '' U, hV_open, hqV, by simp, ?_⟩
    rw [← himg_eq]
    simpa [chartAt_self_eq, Function.comp_def] using hU_cd
  · intro hg
    rw [FrechetLie.isSmooth_iff]
    intro p
    have hcont_at : ContinuousAt f p := by
      have hc : ContinuousAt
          (h.symm ∘ (fun z : F × F ↦ h (f (h.symm z.1, h.symm z.2))) ∘ hprod) p :=
        h.symm.continuous.continuousAt.comp
          ((FrechetLie.isSmooth_iff.mp hg (hprod p)).1.comp hprod.continuous.continuousAt)
      have heq : (h.symm ∘ (fun z : F × F ↦ h (f (h.symm z.1, h.symm z.2))) ∘ hprod) = f :=
        funext fun z ↦ by simp [hprod, Function.comp_apply]
      rw [← heq]; exact hc
    refine ⟨hcont_at, Set.univ, isOpen_univ, trivial, by simp, ?_⟩
    have himg : (chartAt (F × F) p) '' (Set.univ : Set (M × M)) = Set.univ := by
      simp only [FrechetLie.prodChartedSpaceDirect_chartAt]
      ext z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨(h.symm z.1, h.symm z.2), trivial, ?_⟩⟩
      change (h (h.symm z.1), h (h.symm z.2)) = z
      simp
    rw [himg]
    have hcd_univ := FrechetLie.isSmooth_vectorSpace_iff.mp hg
    have hfun_eq :
        (chartAt F (f p) ∘ f ∘ (chartAt (F × F) p).symm) =
          fun q : F × F ↦ h (f (h.symm q.1, h.symm q.2)) := by
      simp only [FrechetLie.prodChartedSpaceDirect_chartAt]; rfl
    rw [hfun_eq]
    exact BastianiDiff.contDiff_iff_contDiffOn_univ.mp hcd_univ

/-- A curve `c : ℝ → M` is a Fréchet-$C^1$ curve (`IsFrechetC1Curve F c`) if `c` is continuous
and in every chart `e ∈ atlas (H := F) M`, `e ∘ c` admits a continuous `HasTVSDerivAt`
derivative on `c ⁻¹' e.source`. -/
@[nolint defsWithUnderscore]
def IsFrechetC1Curve (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M] (c : ℝ → M) : Prop :=
  Continuous c ∧ ∀ ⦃e : OpenPartialHomeomorph M F⦄, e ∈ atlas (H := F) M →
    ∃ γ' : ℝ → F, ContinuousOn γ' (c ⁻¹' e.source) ∧
      ∀ t ∈ c ⁻¹' e.source, HasTVSDerivAt (e ∘ c) (γ' t) t

/-- Definitional expansion of `IsFrechetC1Curve`. -/
theorem isFrechetC1Curve_def (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M] (c : ℝ → M) :
    IsFrechetC1Curve F c =
      (Continuous c ∧ ∀ ⦃e : OpenPartialHomeomorph M F⦄, e ∈ atlas (H := F) M →
        ∃ γ' : ℝ → F, ContinuousOn γ' (c ⁻¹' e.source) ∧
          ∀ t ∈ c ⁻¹' e.source, HasTVSDerivAt (e ∘ c) (γ' t) t) := by rfl

/-- Characterization of `IsFrechetC1Curve` for `chartedSpaceOfGlobalHomeomorph h`. -/
theorem isFrechetC1Curve_ofGlobalHomeomorph_iff {F M : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [TopologicalSpace M] (h : M ≃ₜ F) {c : ℝ → M} :
    @IsFrechetC1Curve F _ _ _ M _ (chartedSpaceOfGlobalHomeomorph h) c ↔
      ∃ γ' : ℝ → F, Continuous γ' ∧ ∀ t : ℝ, HasTVSDerivAt (h ∘ c) (γ' t) t := by
  let _ : ChartedSpace F M := chartedSpaceOfGlobalHomeomorph h
  constructor
  · rintro ⟨-, hchart⟩
    obtain ⟨γ', hγ'_c, hγ'_d⟩ := hchart (Set.mem_singleton _)
    exact ⟨γ', continuousOn_univ.mp (by simpa using hγ'_c), fun t ↦ hγ'_d t (by simp)⟩
  · rintro ⟨γ', hγ'_c, hγ'_d⟩
    have hc_chart : Continuous (h ∘ c) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hγ'_d t).continuousAt
    refine ⟨(h.continuous_symm.comp hc_chart).congr fun t ↦ by simp, ?_⟩
    rintro _ rfl; exact ⟨γ', hγ'_c.continuousOn, fun t _ ↦ hγ'_d t⟩

/-- **Fréchet Lie Group** (finite- or infinite-dimensional model space `F`): smooth Fréchet
manifold group (`FrechetLie.IsFrechetLieGroup F G`) of exponential type satisfying conditions
(ii)–(vi) of Omori's regular Fréchet Lie group definition without restricting `F` to be
infinite-dimensional. -/
@[mk_iff]
structure IsFrechetLieGroup
    (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (G : Type*) [MetricSpace G] [Group G] [IsTopologicalGroup G]
    [instChartedSpace : ChartedSpace F G]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [UniformSpace 𝔤] [IsUniformAddGroup 𝔤] [ContinuousSMul ℝ 𝔤]
    [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    (tangentEquiv : 𝔤 ≃L[ℝ] F) (expMap : 𝔤 → G) (Ad : G → 𝔤 → 𝔤) : Prop
    extends FrechetLie.IsFrechetLieGroup F G where
  /-- (ii) `(G, 𝔤)` is a topological group of exponential type via `expMap` and `Ad`. -/
  isExponentialTypeGroup : IsExponentialTypeGroup G 𝔤 expMap Ad
  /-- (iv) The Lie bracket on `𝔤` (isomorphic to `T_1 G ≃ F` via `tangentEquiv`) is continuous. -/
  continuous_lie : Continuous (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆)
  /-- (v, part 1) The exponential map `expMap : 𝔤 → G` is smooth. -/
  smooth_exp : FrechetLie.IsSmooth 𝔤 F expMap
  /-- (v, part 2) For every `u : 𝔤`, `t ↦ expMap (t • u)` has tangent derivative `u` at `t = 0`. -/
  deriv_exp_smul_zero :
    ∀ u : 𝔤, HasTVSDerivAt (chartAt F (1 : G) ∘ fun t : ℝ ↦ expMap (t • u)) (tangentEquiv u) 0
  /-- (vi) `omoriC1Space expMap` coincides with the set of all Fréchet-$C^1$ curves in `G`. -/
  omoriC1Space_eq_frechetC1 : omoriC1Space expMap = {c : ℝ → G | IsFrechetC1Curve F c}

/-- **Regular Fréchet Lie Group** (Omori 1997, p. 63, Def. 1.1): conditions (i)–(vi), requiring an
infinite-dimensional Fréchet model space `F` together with `IsFrechetLieGroup`. -/
@[mk_iff]
structure IsRegularFrechetLieGroup
    (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (G : Type*) [MetricSpace G] [Group G] [IsTopologicalGroup G]
    [instChartedSpace : ChartedSpace F G]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [UniformSpace 𝔤] [IsUniformAddGroup 𝔤] [ContinuousSMul ℝ 𝔤]
    [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    (tangentEquiv : 𝔤 ≃L[ℝ] F) (expMap : 𝔤 → G) (Ad : G → 𝔤 → 𝔤) : Prop
    extends toPapersIsFrechetLieGroup :
      IsFrechetLieGroup F G 𝔤 tangentEquiv expMap Ad where
  /-- (i) The Fréchet model space `F` of `G` is infinite-dimensional. -/
  not_finiteDimensional : ¬ FiniteDimensional ℝ F

/-- `IsRegularFrechetLieGroup` holds iff `F` is infinite-dimensional and `IsFrechetLieGroup` holds.
-/
theorem isRegularFrechetLieGroup_iff_and
    (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (G : Type*) [MetricSpace G] [Group G] [IsTopologicalGroup G] [ChartedSpace F G]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [UniformSpace 𝔤] [IsUniformAddGroup 𝔤] [ContinuousSMul ℝ 𝔤]
    [LocallyConvexSpace ℝ 𝔤] [CompleteSpace 𝔤] [T2Space 𝔤]
    (tangentEquiv : 𝔤 ≃L[ℝ] F) (expMap : 𝔤 → G) (Ad : G → 𝔤 → 𝔤) :
    IsRegularFrechetLieGroup F G 𝔤 tangentEquiv expMap Ad ↔
      ¬ FiniteDimensional ℝ F ∧ IsFrechetLieGroup F G 𝔤 tangentEquiv expMap Ad :=
  ⟨fun h ↦ ⟨h.not_finiteDimensional, h.toPapersIsFrechetLieGroup⟩,
    fun ⟨hinf, hgrp⟩ ↦ ⟨hgrp, hinf⟩⟩

/-- Equivalence between Omori differentiability and Fréchet-$C^1$ differentiability on
`Multiplicative E` for any real Fréchet space `E`. -/
theorem omoriC1Space_multiplicative_eq_frechetC1 (E : Type*)
    [AddCommGroup E] [Module ℝ E] [MetricSpace E] [hE : IsFrechetSpace ℝ E] :
    have := hE.isUniformAddGroup
    omoriC1Space (Multiplicative.ofAdd : E → Multiplicative E) =
      {c : ℝ → Multiplicative E |
        @IsFrechetC1Curve E _ _ _ (Multiplicative E) _
          (chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph E)) c} := by
  have := hE.isUniformAddGroup
  let _ : ChartedSpace E (Multiplicative E) :=
    chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph E)
  ext c
  rw [mem_omoriC1Space_iff, mem_ofPred_eq, isFrechetC1Curve_ofGlobalHomeomorph_iff]
  let γ : ℝ → E := multiplicativeToAddHomeomorph E ∘ c
  constructor
  · rintro ⟨X, hX_cont, hX_omori⟩
    refine ⟨X, hX_cont, fun t₀ ↦ ?_⟩
    rw [hasTVSDerivAt_iff]
    have hunif := tendstoUniformlyOn_multiplicative_iff.mp ((hX_omori t₀).2 (-2) 2 (by norm_num))
    have htend0 :
        Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t₀ + h) - γ t₀) - X t₀) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [(PolynormableSpace.hasBasis_zero_ball ℝ E).tendsto_right_iff]
      intro q hq
      have hball_mem : {z : E | q z < 1} ∈ 𝓝 (0 : E) := by
        rw [← q.ball_zero_eq]; exact (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_of_mem hq
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif {z : E | q z < 1} hball_mem)
      let δ : ℝ := min (1 / 2) (1 / ((N : ℝ) + 1))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
        self_mem_nhdsWithin] with h hh_ball hh_ne
      have hh_abs : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
      have hh_pos : 0 < |h| := abs_pos.mpr hh_ne
      have hh_half : |h| < 1 / 2 := hh_abs.trans_le (min_le_left _ _)
      have hh_N : |h| < 1 / ((N : ℝ) + 1) := hh_abs.trans_le (min_le_right _ _)
      let n : ℕ := ⌊|h|⁻¹⌋₊
      have hn_ge_N : N ≤ n := Nat.le_floor <| by
        have hlt : (N : ℝ) + 1 < |h|⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) hh_pos]; simpa only [one_div] using hh_N
        linarith
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      let s : ℝ := ((n + 1 : ℕ) : ℝ) * h
      have hs_div : s / ((n + 1 : ℕ) : ℝ) = h := mul_div_cancel_left₀ h hn1_pos.ne'
      have hs_abs_ge : 1 ≤ |s| := by
        rw [abs_mul, abs_of_pos hn1_pos]
        have hlt : |h|⁻¹ < ((n + 1 : ℕ) : ℝ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one |h|⁻¹
        calc (1 : ℝ) = |h|⁻¹ * |h| := (inv_mul_cancel₀ hh_pos.ne').symm
          _ ≤ ((n + 1 : ℕ) : ℝ) * |h| := mul_le_mul_of_nonneg_right hlt.le hh_pos.le
      have hs_abs_le : |s| ≤ 2 := by
        rw [abs_mul, abs_of_pos hn1_pos, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hle : (n : ℝ) * |h| ≤ 1 := by
          calc (n : ℝ) * |h| ≤ |h|⁻¹ * |h| :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hh_pos.le)) hh_pos.le
            _ = 1 := inv_mul_cancel₀ hh_pos.ne'
        linarith
      have hs_ne : s ≠ 0 := fun hs0 ↦ by rw [hs0, abs_zero] at hs_abs_ge; linarith
      have hpow_toAdd :
          Multiplicative.toAdd ((c (t₀ + s / ((n + 1 : ℕ) : ℝ)) * (c t₀)⁻¹) ^ (n + 1)) =
            ((n + 1 : ℕ) : ℝ) • (γ (t₀ + s / ((n + 1 : ℕ) : ℝ)) - γ t₀) := by
        simp only [γ, Function.comp_apply, multiplicativeToAddHomeomorph_apply, toAdd_pow,
          toAdd_mul, toAdd_inv, ← sub_eq_add_neg, Nat.cast_smul_eq_nsmul]
      have hN_spec : q (((n + 1 : ℕ) : ℝ) • (γ (t₀ + s / ((n + 1 : ℕ) : ℝ)) - γ t₀) -
          s • X t₀) < 1 := by
        simpa only [mem_ofPred_eq, toAdd_ofAdd, hpow_toAdd] using
          hN n hn_ge_N s (abs_le.mp hs_abs_le)
      have hrel : h⁻¹ • (γ (t₀ + h) - γ t₀) - X t₀ =
          s⁻¹ • (((n + 1 : ℕ) : ℝ) • (γ (t₀ + s / ((n + 1 : ℕ) : ℝ)) - γ t₀) - s • X t₀) := by
        symm
        rw [hs_div, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
        have hinv : s⁻¹ * ((n + 1 : ℕ) : ℝ) = h⁻¹ := by
          dsimp [s]; rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn1_pos.ne', mul_one]
        rw [hinv]
      rw [Seminorm.mem_ball_zero, hrel, map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
      calc |s|⁻¹ * q (((n + 1 : ℕ) : ℝ) • (γ (t₀ + s / ((n + 1 : ℕ) : ℝ)) - γ t₀) - s • X t₀)
          ≤ 1 * q (((n + 1 : ℕ) : ℝ) • (γ (t₀ + s / ((n + 1 : ℕ) : ℝ)) - γ t₀) - s • X t₀) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs_abs_ge) (apply_nonneg q _)
        _ < 1 := by linarith
    simpa only [sub_add_cancel, zero_add] using htend0.add_const (X t₀)
  · rintro ⟨X, hX_cont, hX_deriv⟩
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hX_deriv t).continuousAt
    have hc_cont : Continuous c :=
      ((multiplicativeToAddHomeomorph E).symm.continuous.comp hγ_cont).congr fun t ↦ by simp [γ]
    refine ⟨X, hX_cont, fun t₀ ↦ ⟨hc_cont, fun a b _ ↦ ?_⟩⟩
    refine tendstoUniformlyOn_multiplicative_iff.mpr fun V hV ↦ ?_
    obtain ⟨q, hq, hqV⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp hV
    let π := q.toLocalCompletion
    let πCLM : E →L[ℝ] q.LocalCompletion := ⟨π, q.continuous_toLocalCompletion hq⟩
    let C : ℝ := max |a| |b| + 1
    have hC_pos : 0 < C := by positivity
    have hX_at : ContinuousAt (fun τ : ℝ ↦ πCLM (X τ)) t₀ :=
      πCLM.continuous.continuousAt.comp hX_cont.continuousAt
    have hopen : IsOpen {z : q.LocalCompletion | ‖z - πCLM (X t₀)‖ < 1 / (2 * C)} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    have h0_mem : πCLM (X t₀) ∈ {z : q.LocalCompletion | ‖z - πCLM (X t₀)‖ < 1 / (2 * C)} := by
      simp only [mem_ofPred_eq, sub_self, norm_zero]; positivity
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (hX_at.preimage_mem_nhds (hopen.mem_nhds h0_mem))
    obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
    filter_upwards [eventually_ge_atTop N] with n hn s hs
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hs_le_C : |s| ≤ C := by
      have hmax : |s| ≤ max |a| |b| := abs_le_max_abs_abs hs.1 hs.2
      dsimp [C]; linarith
    have hstep_lt : |s / ((n + 1 : ℕ) : ℝ)| < δ := by
      rw [abs_div, abs_of_pos hn1_pos, div_lt_iff₀ hn1_pos]
      have h1 : C / δ < ((n + 1 : ℕ) : ℝ) :=
        hN.trans_le ((Nat.cast_le.mpr hn).trans (by push_cast; linarith))
      rw [div_lt_iff₀ hδ_pos, mul_comm] at h1
      exact hs_le_C.trans_lt h1
    let h : ℝ := s / ((n + 1 : ℕ) : ℝ)
    let g : ℝ → q.LocalCompletion := fun u ↦ πCLM (γ (t₀ + u * h)) - u • (h • πCLM (X t₀))
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (h • (πCLM (X (t₀ + u * h)) - πCLM (X t₀))) u := by
      intro u _
      have haff : HasTVSDerivAt (fun v : ℝ ↦ γ (t₀ + v * h)) (h • X (t₀ + u * h)) u := by
        simpa only [mul_comm h] using (hX_deriv (t₀ + h * u)).comp_affine t₀ h u
      have hg_tvs := (haff.continuousLinearMap_comp πCLM).sub
        (hasTVSDerivAt_smul_const (h • πCLM (X t₀)) u)
      rw [map_smul, ← smul_sub] at hg_tvs
      exact hasTVSDerivAt_iff_hasDerivAt.mp hg_tvs
    have hg_bound : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        ‖h • (πCLM (X (t₀ + u * h)) - πCLM (X t₀))‖ ≤
          (|s| / ((n + 1 : ℕ) : ℝ)) * (1 / (2 * C)) := fun u hu ↦ by
      have hu_abs : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2.le
      have hdist : dist (t₀ + u * h) t₀ < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
        exact (mul_le_mul_of_nonneg_right hu_abs (abs_nonneg h)).trans_lt
          (by simpa [h] using hstep_lt)
      rw [norm_smul, Real.norm_eq_abs, show |h| = |s| / ((n + 1 : ℕ) : ℝ) by
        dsimp [h]; rw [abs_div, abs_of_pos hn1_pos]]
      exact mul_le_mul_of_nonneg_left (hδ_ball hdist).le (by positivity)
    have hmvt : ‖g 1 - g 0‖ ≤ (|s| / ((n + 1 : ℕ) : ℝ)) * (1 / (2 * C)) * 1 := by
      simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu ↦ (hg_deriv u hu).hasDerivWithinAt) hg_bound 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hg10 : ((n + 1 : ℕ) : ℝ) • (g 1 - g 0) =
        π (((n + 1 : ℕ) : ℝ) • (γ (t₀ + h) - γ t₀) - s • X t₀) := by
      have hnh : ((n + 1 : ℕ) : ℝ) * h = s := mul_div_cancel₀ s hn1_pos.ne'
      simp only [g, πCLM, ContinuousLinearMap.coe_mk', one_mul, zero_mul, add_zero,
        zero_smul, sub_zero, map_sub, map_smul, smul_sub, smul_smul, hnh]; abel
    have hpow_toAdd :
        Multiplicative.toAdd ((c (t₀ + h) * (c t₀)⁻¹) ^ (n + 1)) =
          ((n + 1 : ℕ) : ℝ) • (γ (t₀ + h) - γ t₀) := by
      simp only [γ, Function.comp_apply, multiplicativeToAddHomeomorph_apply, toAdd_pow,
        toAdd_mul, toAdd_inv, ← sub_eq_add_neg, Nat.cast_smul_eq_nsmul]
    refine hqV ?_
    rw [Seminorm.mem_ball_zero, hpow_toAdd, toAdd_ofAdd, ← q.norm_toLocalCompletion, ← hg10,
      norm_smul, Real.norm_eq_abs, abs_of_pos hn1_pos]
    have hprod_le : ((n + 1 : ℕ) : ℝ) * ‖g 1 - g 0‖ ≤ 1 / 2 := by
      calc ((n + 1 : ℕ) : ℝ) * ‖g 1 - g 0‖
          ≤ ((n + 1 : ℕ) : ℝ) * ((|s| / ((n + 1 : ℕ) : ℝ)) * (1 / (2 * C)) * 1) :=
            mul_le_mul_of_nonneg_left hmvt hn1_pos.le
        _ = |s| / (2 * C) := by field_simp [hn1_pos.ne']
        _ ≤ C / (2 * C) := div_le_div_of_nonneg_right hs_le_C (by positivity)
        _ = 1 / 2 := by field_simp [hC_pos.ne']
    linarith

/-- **General Commutative Fréchet Lie Group Theorem**: for any (finite- or infinite-dimensional)
real Fréchet space `E` equipped with a compatible metric and Lie algebra structure with continuous
bracket, `Multiplicative E` satisfies `IsFrechetLieGroup`. -/
theorem isFrechetLieGroup_multiplicative (E : Type*)
    [LieRing E] [LieAlgebra ℝ E] [MetricSpace E] [hE : IsFrechetSpace ℝ E]
    (hlie : Continuous (fun p : E × E ↦ ⁅p.1, p.2⁆)) :
    have := hE.isUniformAddGroup
    have := hE.locallyConvexSpace
    have := hE.completeSpace
    have := hE.t2Space
    IsFrechetLieGroup E (Multiplicative E)
      (instChartedSpace := chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph E)) E
      (ContinuousLinearEquiv.refl ℝ E) Multiplicative.ofAdd (fun _ X ↦ X) := by
  have := hE.isUniformAddGroup
  have := hE.locallyConvexSpace
  have := hE.completeSpace
  have := hE.t2Space
  let _ : ChartedSpace E (Multiplicative E) :=
    chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph E)
  refine
    { toIsSmoothFrechetManifold :=
        isSmoothFrechetManifold_ofGlobalHomeomorph (multiplicativeToAddHomeomorph E)
      isSmooth_div := ?_
      isExponentialTypeGroup := isExponentialTypeGroup_multiplicative E
      continuous_lie := hlie
      smooth_exp := ?_
      deriv_exp_smul_zero := fun u ↦ hasTVSDerivAt_smul_const u 0
      omoriC1Space_eq_frechetC1 := omoriC1Space_multiplicative_eq_frechetC1 E }
  · rw [isSmooth_prod_ofGlobalHomeomorph_iff]
    have heq : (fun q : E × E ↦ multiplicativeToAddHomeomorph E
        ((multiplicativeToAddHomeomorph E).symm q.1 *
          ((multiplicativeToAddHomeomorph E).symm q.2)⁻¹)) = fun q ↦ q.1 - q.2 := by
      ext q; simp [sub_eq_add_neg]
    rw [heq]
    exact BastianiDiff.ContDiff.clm
      (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
  · exact (isSmooth_ofGlobalHomeomorph_iff
      (Homeomorph.refl E) (multiplicativeToAddHomeomorph E)).mpr BastianiDiff.ContDiff.id

/-- **General Commutative Regular Fréchet Lie Group Theorem**: for any infinite-dimensional real
Fréchet space `E` equipped with a compatible metric and Lie algebra structure with continuous
bracket, `Multiplicative E` is a regular Fréchet Lie group. -/
theorem isRegularFrechetLieGroup_multiplicative (E : Type*)
    [LieRing E] [LieAlgebra ℝ E] [MetricSpace E] [hE : IsFrechetSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (hlie : Continuous (fun p : E × E ↦ ⁅p.1, p.2⁆)) :
    have := hE.isUniformAddGroup
    have := hE.locallyConvexSpace
    have := hE.completeSpace
    have := hE.t2Space
    IsRegularFrechetLieGroup E (Multiplicative E)
      (instChartedSpace := chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph E)) E
      (ContinuousLinearEquiv.refl ℝ E) Multiplicative.ofAdd (fun _ X ↦ X) :=
  have := hE.isUniformAddGroup
  have := hE.locallyConvexSpace
  have := hE.completeSpace
  have := hE.t2Space
  let _ : ChartedSpace E (Multiplicative E) :=
    chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph E)
  ⟨isFrechetLieGroup_multiplicative E hlie, hinf⟩

/-- `ℕ → ℝ` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_natSeq : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
  intro _
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ Pi.single n (1 : ℝ)) := by
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
    simpa [Finset.sum_apply, Pi.single_apply, hi] using congrFun hg i
  exact Infinite.not_finite hli.finite

/-- **Infinite-Dimensional Sequence Fréchet Lie Group Witness**: the commutative sequence group
`Multiplicative (ℕ → ℝ)` modeled on `ℕ → ℝ` is a regular Fréchet Lie group. -/
theorem isRegularFrechetLieGroup_multiplicative_natSeq :
    let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
    let _ : LieRing (ℕ → ℝ) := LieRing.ofAssociativeRing
    let hF : IsFrechetSpace ℝ (ℕ → ℝ) :=
      @IsFrechetSpace.pi ℝ ℕ _ _ (fun _ ↦ ℝ) _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
    have := hF.isUniformAddGroup
    have := hF.locallyConvexSpace
    have := hF.completeSpace
    have := hF.t2Space
    IsRegularFrechetLieGroup (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      (instChartedSpace := chartedSpaceOfGlobalHomeomorph (multiplicativeToAddHomeomorph (ℕ → ℝ)))
      (ℕ → ℝ) (ContinuousLinearEquiv.refl ℝ (ℕ → ℝ)) Multiplicative.ofAdd (fun _ X ↦ X) := by
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  let _ : LieRing (ℕ → ℝ) := LieRing.ofAssociativeRing
  let _ : IsFrechetSpace ℝ (ℕ → ℝ) :=
    @IsFrechetSpace.pi ℝ ℕ _ _ (fun _ ↦ ℝ) _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
  refine isRegularFrechetLieGroup_multiplicative (ℕ → ℝ) not_finiteDimensional_natSeq ?_
  have h0 : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ⁅p.1, p.2⁆) = fun _ ↦ 0 := by
    ext p n; simp [Ring.lie_def, mul_comm]
  rw [h0]; exact continuous_const

end FrechetLieGroup

end Papers.arxiv_2602_10926
