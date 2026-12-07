module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_20008.DynamicQOT
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

/-!
# Tensor Couplings and QOT-Compatible Benamou–Brenier Form ($\mathrm{QOT}_C$)

This module formalizes Appendix F (F.1–F.3, `\label{app:BB-form}`, Eqs. (125)–(135)) of Junda
Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal
Transport* (`arXiv:2609.20008v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.20008».tensorCouplings`,
  `Papers.«arxiv-2609.20008».tensorTwoParticleCouplings`,
  `Papers.«arxiv-2609.20008».isCoupling_prodProdProdComm_of_mem_tensorCouplings`,
  `Papers.«arxiv-2609.20008».tensorTwoParticleCouplings_subset`,
  `Papers.«arxiv-2609.20008».staticOT_prod_le_iInf_tensorCoupling`,
  `Papers.«arxiv-2609.20008».tensorTwoParticleCouplings_ssubset`: tensor-product couplings
  $\Pi^2(\mu_0, \mu_1) \subsetneq \Pi(\mu_0 \otimes \mu_0, \mu_1 \otimes \mu_1)$, comparison
  with unconstrained two-particle static OT, and explicit strict-inclusion witness on `Bool`.
* `Papers.«arxiv-2609.20008».IsQOTCompatibleBBFlow`,
  `Papers.«arxiv-2609.20008».isQOTCompatibleBBFlow_rearranged_endpoints`,
  `Papers.«arxiv-2609.20008».qotCompatibleBB`: path-space superposition formulation of the
  QOT-compatible Benamou–Brenier flow and $\mathrm{QOT}_C$.
* `Papers.«arxiv-2609.20008».qotBB_le_qotCompatibleBB`,
  `Papers.«arxiv-2609.20008».qotStatic_le_qotCompatibleBB`,
  `Papers.«arxiv-2609.20008».qotBB_le_qotStatic_eq_qotDynamic_le_qotCompatibleBB`: the full
  hierarchy $\mathrm{QOT}_{BB} \le \mathrm{QOT}_S = \mathrm{QOT}_D \le \mathrm{QOT}_C$.
* `Papers.«arxiv-2609.20008».isQOTCompatibleBBFlow_twoPoint_translation`,
  `Papers.«arxiv-2609.20008».exists_isQOTCompatibleBBFlow_twoPoint_translation`,
  `Papers.«arxiv-2609.20008».qotCompatibleBB_kinetic_twoPoint_translation_lt_top`: non-vacuity and
  finiteness on a translating two-point measure over `ℝ`.

## Source correspondence

* Appendix F (F.1–F.3, `\label{app:BB-form}`, Eqs. (125)–(135), `\ref{eq:static QOT E}`,
  `\ref{eq:static OT E}`, `\ref{eq:QOT compatible BB-form}`) ↔ `tensorCouplings`,
  `tensorTwoParticleCouplings`, `staticOT_prod_le_iInf_tensorCoupling`,
  `tensorTwoParticleCouplings_ssubset`, `IsQOTCompatibleBBFlow`, `qotCompatibleBB`,
  `qotStatic_le_qotCompatibleBB`, `qotBB_le_qotStatic_eq_qotDynamic_le_qotCompatibleBB`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2609_20008

/-! ### Tensor Couplings and Comparison with Unconstrained Two-Particle Static OT -/

section TensorCouplings

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The set of tensor-product couplings $\Pi^2(\mu_0, \mu_1) = \{\gamma \otimes \gamma \mid \gamma
\in \Pi(\mu_0, \mu_1)\}$ on `(X × Y) × (X × Y)`. -/
def tensorCouplings (μ₀ : Measure X) (μ₁ : Measure Y) :
    Set (Measure ((X × Y) × (X × Y))) :=
  {q | ∃ γ, TauCeti.IsCoupling γ μ₀ μ₁ ∧ q = γ.prod γ}

@[grind =]
theorem mem_tensorCouplings_iff (μ₀ : Measure X) (μ₁ : Measure Y)
    (q : Measure ((X × Y) × (X × Y))) :
    q ∈ tensorCouplings μ₀ μ₁ ↔ ∃ γ, TauCeti.IsCoupling γ μ₀ μ₁ ∧ q = γ.prod γ :=
  Iff.rfl

/-- The set of rearranged tensor-product two-particle couplings on `(X × X) × (Y × Y)`, obtained by
pushing `γ.prod γ` forward along `w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))`. -/
def tensorTwoParticleCouplings (μ₀ : Measure X) (μ₁ : Measure Y) :
    Set (Measure ((X × X) × (Y × Y))) :=
  {q | ∃ γ, TauCeti.IsCoupling γ μ₀ μ₁ ∧
    q = (γ.prod γ).map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))}

@[grind =]
theorem mem_tensorTwoParticleCouplings_iff (μ₀ : Measure X) (μ₁ : Measure Y)
    (q : Measure ((X × X) × (Y × Y))) :
    q ∈ tensorTwoParticleCouplings μ₀ μ₁ ↔
      ∃ γ, TauCeti.IsCoupling γ μ₀ μ₁ ∧
        q = (γ.prod γ).map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)) :=
  Iff.rfl

/-- Every tensor coupling `q ∈ tensorCouplings μ₀ μ₁` of a finite source measure `μ₀`, rearranged
to `(X × X) × (Y × Y)`, is a coupling of `μ₀.prod μ₀` and `μ₁.prod μ₁`. -/
theorem isCoupling_prodProdProdComm_of_mem_tensorCouplings {μ₀ : Measure X} [IsFiniteMeasure μ₀]
    {μ₁ : Measure Y} {q : Measure ((X × Y) × (X × Y))} (hq : q ∈ tensorCouplings μ₀ μ₁) :
    TauCeti.IsCoupling (q.map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)))
      (μ₀.prod μ₀) (μ₁.prod μ₁) := by
  obtain ⟨γ, hγ, rfl⟩ := hq
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  exact hγ.prodProdProdComm hγ

/-- Inclusion of tensor couplings in two-particle product couplings:
$\Pi^2(\mu_0, \mu_1) \subseteq \Pi(\mu_0 \otimes \mu_0, \mu_1 \otimes \mu_1)$. -/
theorem tensorTwoParticleCouplings_subset (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    (μ₁ : Measure Y) :
    tensorTwoParticleCouplings μ₀ μ₁ ⊆
      {q | TauCeti.IsCoupling q (μ₀.prod μ₀) (μ₁.prod μ₁)} := by
  rintro q ⟨γ, hγ, rfl⟩
  exact isCoupling_prodProdProdComm_of_mem_tensorCouplings ⟨γ, hγ, rfl⟩

/-- Unconstrained two-particle static OT bounds the infimum over rearranged tensor-product
couplings `γ.prod γ` from below for any cost `C : (X × X) → (Y × Y) → ℝ≥0∞`. -/
theorem staticOT_prod_le_iInf_tensorCoupling (C : (X × X) → (Y × Y) → ℝ≥0∞)
    (μ₀ : Measure X) [IsFiniteMeasure μ₀] (μ₁ : Measure Y) :
    staticOT C (μ₀.prod μ₀) (μ₁.prod μ₁) ≤
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁),
        ∫⁻ w, C (w.1.1, w.2.1) (w.1.2, w.2.2) ∂(γ.prod γ) := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  have hq : TauCeti.IsCoupling
      ((γ.prod γ).map fun w : (X × Y) × (X × Y) ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)))
      (μ₀.prod μ₀) (μ₁.prod μ₁) :=
    isCoupling_prodProdProdComm_of_mem_tensorCouplings ⟨γ, hγ, rfl⟩
  have hmap : Measurable fun w : (X × Y) × (X × Y) ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)) := by
    fun_prop
  exact (staticOT_le hq).trans (by
    rw [staticOTCost_def]
    exact lintegral_map_le (fun p : (X × X) × (Y × Y) ↦ C p.1 p.2) hmap.aemeasurable)

/-- In particular, unconstrained two-particle static OT with rearranged path-action cost bounds
static QOT from below. -/
theorem staticOT_prod_pathAction_le_qotStatic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (L : ℝ → E → E → E → E → ℝ≥0∞)
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    staticOT (fun p q : E × E ↦ pathAction L (p.1, q.1) (p.2, q.2))
        (μ₀.prod μ₀) (μ₁.prod μ₁) ≤
      qotStatic L μ₀ μ₁ :=
  staticOT_prod_le_iInf_tensorCoupling (fun p q : E × E ↦ pathAction L (p.1, q.1) (p.2, q.2))
    μ₀ μ₁

/-! ### Strict Inclusion $\Pi^2(\mu_0, \mu_1) \subsetneq \Pi(\mu_0 \otimes \mu_0, \mu_1 \otimes
\mu_1)$ on `Bool` -/

/-- The finite two-point measure `Measure.dirac true + Measure.dirac false` on `Bool`. -/
def boolTwoPointMeasure : Measure Bool :=
  Measure.dirac true + Measure.dirac false

instance instIsFiniteMeasureBoolTwoPointMeasure : IsFiniteMeasure boolTwoPointMeasure := by
  rw [boolTwoPointMeasure]
  infer_instance

/-- The diagonal coupling `Measure.dirac (true, true) + Measure.dirac (false, false)` of
`boolTwoPointMeasure` with itself. -/
def boolDiagonalCoupling : Measure (Bool × Bool) :=
  Measure.dirac (true, true) + Measure.dirac (false, false)

/-- The anti-diagonal coupling `Measure.dirac (true, false) + Measure.dirac (false, true)` of
`boolTwoPointMeasure` with itself. -/
def boolAntiDiagonalCoupling : Measure (Bool × Bool) :=
  Measure.dirac (true, false) + Measure.dirac (false, true)

/-- `boolDiagonalCoupling` is a coupling of `boolTwoPointMeasure` with itself. -/
theorem isCoupling_boolDiagonalCoupling :
    TauCeti.IsCoupling boolDiagonalCoupling boolTwoPointMeasure boolTwoPointMeasure :=
  (TauCeti.isCoupling_dirac_dirac true true).add (TauCeti.isCoupling_dirac_dirac false false)

/-- `boolAntiDiagonalCoupling` is a coupling of `boolTwoPointMeasure` with itself. -/
theorem isCoupling_boolAntiDiagonalCoupling :
    TauCeti.IsCoupling boolAntiDiagonalCoupling boolTwoPointMeasure boolTwoPointMeasure := by
  have h := (TauCeti.isCoupling_dirac_dirac true false).add
    (TauCeti.isCoupling_dirac_dirac false true)
  rw [add_comm (Measure.dirac false) (Measure.dirac true)] at h
  exact h

/-- The correlated mixture of the diagonal two-particle plan and the anti-diagonal two-particle
plan on `(Bool × Bool) × (Bool × Bool)`. -/
def boolCorrelatedTwoParticlePlan : Measure ((Bool × Bool) × (Bool × Bool)) :=
  (2 : ℝ≥0)⁻¹ • ((boolDiagonalCoupling.prod boolDiagonalCoupling).map
      fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))) +
    (2 : ℝ≥0)⁻¹ • ((boolAntiDiagonalCoupling.prod boolAntiDiagonalCoupling).map
      fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)))

/-- `boolCorrelatedTwoParticlePlan` is a coupling of `boolTwoPointMeasure.prod boolTwoPointMeasure`
with itself, but does not belong to `tensorTwoParticleCouplings boolTwoPointMeasure
boolTwoPointMeasure`. -/
theorem boolCorrelatedTwoParticlePlan_isCoupling_and_notMem :
    TauCeti.IsCoupling boolCorrelatedTwoParticlePlan
      (boolTwoPointMeasure.prod boolTwoPointMeasure)
      (boolTwoPointMeasure.prod boolTwoPointMeasure) ∧
    boolCorrelatedTwoParticlePlan ∉
      tensorTwoParticleCouplings boolTwoPointMeasure boolTwoPointMeasure := by
  have hid := isCoupling_boolDiagonalCoupling
  have hanti := isCoupling_boolAntiDiagonalCoupling
  have : IsFiniteMeasure boolDiagonalCoupling := hid.isFiniteMeasure
  have : IsFiniteMeasure boolAntiDiagonalCoupling := hanti.isFiniteMeasure
  have hab : (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 1 := by ext; push_cast; norm_num
  have hcoupl : TauCeti.IsCoupling boolCorrelatedTwoParticlePlan
      (boolTwoPointMeasure.prod boolTwoPointMeasure)
      (boolTwoPointMeasure.prod boolTwoPointMeasure) :=
    (hid.prodProdProdComm hid).smul_add_smul (hanti.prodProdProdComm hanti) hab
  refine ⟨hcoupl, ?_⟩
  rintro ⟨γ, hγ, hq⟩
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have h_eval (p₁ p₂ : Bool × Bool) (ν : Measure (Bool × Bool)) [SFinite ν] :
      ((ν.prod ν).map fun w : (Bool × Bool) × (Bool × Bool) ↦
        ((w.1.1, w.2.1), (w.1.2, w.2.2))) {(p₁, p₂)} =
        ν {(p₁.1, p₂.1)} * ν {(p₁.2, p₂.2)} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hpre : (fun w : (Bool × Bool) × (Bool × Bool) ↦
        ((w.1.1, w.2.1), (w.1.2, w.2.2))) ⁻¹' {(p₁, p₂)} =
        {(p₁.1, p₂.1)} ×ˢ {(p₁.2, p₂.2)} := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp [Prod.ext_iff, and_assoc, and_left_comm]
    rw [hpre, Measure.prod_prod]
  have hid_tt : boolDiagonalCoupling {(true, true)} = 1 := by simp [boolDiagonalCoupling]
  have hid_tf : boolDiagonalCoupling {(true, false)} = 0 := by simp [boolDiagonalCoupling]
  have hanti_tt : boolAntiDiagonalCoupling {(true, true)} = 0 := by
    simp [boolAntiDiagonalCoupling]
  have hanti_tf : boolAntiDiagonalCoupling {(true, false)} = 1 := by
    simp [boolAntiDiagonalCoupling]
  have h1 := congrArg (fun m : Measure ((Bool × Bool) × (Bool × Bool)) ↦
    m {((true, true), (true, true))}) hq
  have h2 := congrArg (fun m : Measure ((Bool × Bool) × (Bool × Bool)) ↦
    m {((true, true), (false, false))}) hq
  have h3 := congrArg (fun m : Measure ((Bool × Bool) × (Bool × Bool)) ↦
    m {((true, true), (true, false))}) hq
  simp only [boolCorrelatedTwoParticlePlan, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    h_eval, hid_tt, hid_tf, hanti_tt, hanti_tf, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
  have hc0 : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have htt_ne : γ {(true, true)} ≠ 0 := fun h0 ↦ hc0 (by rw [h0, zero_mul] at h1; exact h1)
  have htf_ne : γ {(true, false)} ≠ 0 := fun h0 ↦ hc0 (by rw [h0, zero_mul] at h2; exact h2)
  exact mul_ne_zero htt_ne htf_ne h3.symm

/-- Strict inclusion of tensor couplings in two-particle product couplings on `Bool`:
$\Pi^2(\mu_0, \mu_0) \subsetneq \Pi(\mu_0 \otimes \mu_0, \mu_0 \otimes \mu_0)$. -/
theorem tensorTwoParticleCouplings_ssubset :
    tensorTwoParticleCouplings boolTwoPointMeasure boolTwoPointMeasure ⊂
      {q | TauCeti.IsCoupling q
        (boolTwoPointMeasure.prod boolTwoPointMeasure)
        (boolTwoPointMeasure.prod boolTwoPointMeasure)} :=
  ⟨tensorTwoParticleCouplings_subset boolTwoPointMeasure boolTwoPointMeasure,
    fun hsub ↦ boolCorrelatedTwoParticlePlan_isCoupling_and_notMem.2
      (hsub boolCorrelatedTwoParticlePlan_isCoupling_and_notMem.1)⟩

end TensorCouplings

/-! ### Path-Space QOT-Compatible Benamou–Brenier Form ($\mathrm{QOT}_C$) and Hierarchy -/

section QOTCompatibleBB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- A two-particle flow `(π, u₁, u₂)` is a **QOT-compatible BB flow** if it is an admissible BB
flow admitting a superposition measure `η` on the path space `C(Set.Icc (0 : ℝ) 1, E × E)` whose
time-`t` evaluations push forward to `π t`, whose rearranged `(0, 1)`-endpoint law equals `γ ⊗ γ`
for some `γ ∈ Π(μ₀, μ₁)`, and whose `η`-almost every path is a `C¹` integral curve of
`(u₁, u₂)` on `(0, 1)`. -/
structure IsQOTCompatibleBBFlow (μ₀ μ₁ : Measure E) (π : ℝ → Measure (E × E))
    (u₁ u₂ : ℝ → E × E → E) : Prop where
  /-- The two-particle flow `(π, u₁, u₂)` is an admissible BB flow. -/
  admissible : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂
  /-- Path-space superposition representation with QOT-compatible endpoint law `γ ⊗ γ`. -/
  exists_superposition :
    ∃ (η : Measure C(Set.Icc (0 : ℝ) 1, E × E)) (γ : Measure (E × E)),
      TauCeti.IsCoupling γ μ₀ μ₁ ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), η.map (fun Γ ↦ Γ ⟨t, ht⟩) = π t) ∧
      (let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
       let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
       η.map (fun Γ ↦ (((Γ t₀).1, (Γ t₁).1), ((Γ t₀).2, (Γ t₁).2))) = γ.prod γ) ∧
      ∀ᵐ Γ ∂η, ∃ x y : ℝ → E, ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧
        (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), Γ ⟨t, ht⟩ = (x t, y t)) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv x t = u₁ t (x t, y t) ∧ deriv y t = u₂ t (x t, y t))

/-- Pushing the path-space superposition measure `η` of a QOT-compatible BB flow forward along
the two-particle endpoint evaluation `Γ ↦ (Γ 0, Γ 1)` lands in
`tensorTwoParticleCouplings μ₀ μ₁`. -/
theorem isQOTCompatibleBBFlow_rearranged_endpoints {μ₀ μ₁ : Measure E}
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E}
    (h : IsQOTCompatibleBBFlow μ₀ μ₁ π u₁ u₂) :
    let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
    ∃ η : Measure C(Set.Icc (0 : ℝ) 1, E × E),
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), η.map (fun Γ ↦ Γ ⟨t, ht⟩) = π t) ∧
      η.map (fun Γ ↦ (Γ t₀, Γ t₁)) ∈ tensorTwoParticleCouplings μ₀ μ₁ := by
  obtain ⟨η, γ, hγ, hslice, hend, -⟩ := h.exists_superposition
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  let f : C(Set.Icc (0 : ℝ) 1, E × E) → (E × E) × (E × E) :=
    fun Γ ↦ (((Γ t₀).1, (Γ t₁).1), ((Γ t₀).2, (Γ t₁).2))
  let g : (E × E) × (E × E) → (E × E) × (E × E) :=
    fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))
  have hf : Measurable f :=
    ((ContinuousMap.measurable_eval t₀).fst.prodMk
      (ContinuousMap.measurable_eval t₁).fst).prodMk
      ((ContinuousMap.measurable_eval t₀).snd.prodMk
        (ContinuousMap.measurable_eval t₁).snd)
  have hg : Measurable g := by fun_prop
  refine ⟨η, hslice, γ, hγ, ?_⟩
  have hcomp : g ∘ f = fun Γ : C(Set.Icc (0 : ℝ) 1, E × E) ↦ (Γ t₀, Γ t₁) := by
    ext Γ <;> rfl
  rw [← hcomp, ← Measure.map_map hg hf, hend]

/-- **QOT-compatible BB-form** ($\mathrm{QOT}_C(\mu_0, \mu_1)$): the infimum of the two-particle
population action over all QOT-compatible BB flows `(π, u₁, u₂)`. -/
def qotCompatibleBB (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (u₂ : ℝ → E × E → E)
    (_ : IsQOTCompatibleBBFlow μ₀ μ₁ π u₁ u₂),
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t)

@[grind =]
theorem qotCompatibleBB_def (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotCompatibleBB L μ₀ μ₁ =
      ⨅ (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (u₂ : ℝ → E × E → E)
        (_ : IsQOTCompatibleBBFlow μ₀ μ₁ π u₁ u₂),
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t) :=
  (rfl)

/-- Every QOT-compatible BB flow bounds `qotCompatibleBB L μ₀ μ₁` from above. -/
theorem qotCompatibleBB_le {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E}
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E}
    (h : IsQOTCompatibleBBFlow μ₀ μ₁ π u₁ u₂) :
    qotCompatibleBB L μ₀ μ₁ ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t) :=
  iInf₂_le π u₁ |>.trans (iInf₂_le u₂ h)

/-- A lower bound valid for every QOT-compatible BB flow bounds `qotCompatibleBB L μ₀ μ₁` from
below. -/
theorem le_qotCompatibleBB {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E} {a : ℝ≥0∞}
    (h : ∀ π u₁ u₂, IsQOTCompatibleBBFlow μ₀ μ₁ π u₁ u₂ →
      a ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t)) :
    a ≤ qotCompatibleBB L μ₀ μ₁ :=
  le_iInf₂ fun π u₁ ↦ le_iInf₂ (h π u₁)

/-- **The BB-form is bounded above by the QOT-compatible BB-form** ($\mathrm{QOT}_{BB}(\mu_0, \mu_1)
\le \mathrm{QOT}_C(\mu_0, \mu_1)$). -/
theorem qotBB_le_qotCompatibleBB (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotBB L μ₀ μ₁ ≤ qotCompatibleBB L μ₀ μ₁ :=
  le_qotCompatibleBB fun _ _ _ h ↦ qotBB_le h.admissible

/-- **Static QOT is bounded above by the QOT-compatible BB-form** ($\mathrm{QOT}_S(\mu_0, \mu_1) \le
\mathrm{QOT}_C(\mu_0, \mu_1)$) for any jointly measurable Lagrangian `L` and finite source measure
`μ₀`, without requiring an optimal travelling pair family. -/
theorem qotStatic_le_qotCompatibleBB {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hL : IsMeasurableLagrangian L) (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotStatic L μ₀ μ₁ ≤ qotCompatibleBB L μ₀ μ₁ := by
  refine le_qotCompatibleBB fun π u₁ u₂ h ↦ ?_
  obtain ⟨η, γ, hγ, hslice, hend, hae⟩ := h.exists_superposition
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  have hη_univ : η Set.univ = (μ₀.prod μ₀) Set.univ := by
    calc η Set.univ
        = (η.map fun Γ ↦ Γ t₀) Set.univ := by
            rw [Measure.map_apply (ContinuousMap.measurable_eval t₀) MeasurableSet.univ,
              Set.preimage_univ]
      _ = π 0 Set.univ := by rw [hslice 0 (Set.left_mem_Icc.2 zero_le_one)]
      _ = (μ₀.prod μ₀) Set.univ := by rw [h.admissible.init_eq]
  have : IsFiniteMeasure η := ⟨hη_univ ▸ measure_lt_top (μ₀.prod μ₀) Set.univ⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc (0 : ℝ) 1 zero_le_one
  have heval_cont : Continuous fun p : ℝ × C(Set.Icc (0 : ℝ) 1, E × E) ↦ p.2 (clamp p.1) :=
    continuous_snd.eval (continuous_projIcc.comp continuous_fst)
  have heval_meas : Measurable fun p : ℝ × C(Set.Icc (0 : ℝ) 1, E × E) ↦ p.2 (clamp p.1) :=
    heval_cont.measurable
  let F : ℝ × C(Set.Icc (0 : ℝ) 1, E × E) → ℝ≥0∞ :=
    fun p ↦ L p.1 (p.2 (clamp p.1)).1 (p.2 (clamp p.1)).2
      (u₁ p.1 (p.2 (clamp p.1))) (u₂ p.1 (p.2 (clamp p.1)))
  have hu₁ : Measurable (Function.uncurry u₁) := h.admissible.measurable_u₁
  have hu₂ : Measurable (Function.uncurry u₂) := h.admissible.measurable_u₂
  have hF_meas : Measurable F :=
    hL.comp (measurable_fst.prodMk
      (heval_meas.fst.prodMk (heval_meas.snd.prodMk
        ((hu₁.comp (measurable_fst.prodMk heval_meas)).prodMk
          (hu₂.comp (measurable_fst.prodMk heval_meas))))))
  have h_slice_int :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ Γ, F (t, Γ) ∂η := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hFt : Measurable fun p : E × E ↦ L t p.1 p.2 (u₁ t p) (u₂ t p) :=
      hL.comp (measurable_const.prodMk
        (measurable_fst.prodMk (measurable_snd.prodMk
          ((hu₁.comp measurable_prodMk_left).prodMk (hu₂.comp measurable_prodMk_left)))))
    rw [← hslice t ht',
      lintegral_map hFt (ContinuousMap.measurable_eval (⟨t, ht'⟩ : Set.Icc (0 : ℝ) 1))]
    refine lintegral_congr fun Γ ↦ ?_
    simp only [F, clamp, Set.projIcc_of_mem zero_le_one ht']
  have h_swap :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ Γ, F (t, Γ) ∂η) =
        ∫⁻ Γ, (∫⁻ t in Set.Ioo (0 : ℝ) 1, F (t, Γ)) ∂η :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  let endMap : C(Set.Icc (0 : ℝ) 1, E × E) → (E × E) × (E × E) :=
    fun Γ ↦ (((Γ t₀).1, (Γ t₁).1), ((Γ t₀).2, (Γ t₁).2))
  have hendMap_meas : Measurable endMap :=
    ((ContinuousMap.measurable_eval t₀).fst.prodMk
      (ContinuousMap.measurable_eval t₁).fst).prodMk
      ((ContinuousMap.measurable_eval t₀).snd.prodMk
        (ContinuousMap.measurable_eval t₁).snd)
  have h_ae_le :
      ∀ᵐ Γ ∂η, pathAction L (endMap Γ).1 (endMap Γ).2 ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, F (t, Γ) := by
    filter_upwards [hae] with Γ hΓ
    obtain ⟨x, y, hx, hy, hxy_eq, hode⟩ := hΓ
    have hcurve : IsTravellingPairCurve (endMap Γ).1 (endMap Γ).2 x y := by
      refine ⟨hx, hy, ?_, ?_, ?_, ?_⟩
      · exact congrArg Prod.fst (hxy_eq 0 (Set.left_mem_Icc.2 zero_le_one)).symm
      · exact congrArg Prod.fst (hxy_eq 1 (Set.right_mem_Icc.2 zero_le_one)).symm
      · exact congrArg Prod.snd (hxy_eq 0 (Set.left_mem_Icc.2 zero_le_one)).symm
      · exact congrArg Prod.snd (hxy_eq 1 (Set.right_mem_Icc.2 zero_le_one)).symm
    refine (pathAction_le_pairCurveAction hcurve).trans_eq ?_
    rw [pairCurveAction_def]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    simp only [F, clamp, Set.projIcc_of_mem zero_le_one ht', hxy_eq t ht',
      (hode t ht).1, (hode t ht).2]
  calc qotStatic L μ₀ μ₁
      ≤ ∫⁻ q, pathAction L q.1 q.2 ∂(γ.prod γ) := qotStatic_le hγ
    _ = ∫⁻ q, pathAction L q.1 q.2 ∂(η.map endMap) := by rw [hend]
    _ ≤ ∫⁻ Γ, pathAction L (endMap Γ).1 (endMap Γ).2 ∂η :=
        lintegral_map_le (fun q : (E × E) × (E × E) ↦ pathAction L q.1 q.2)
          hendMap_meas.aemeasurable
    _ ≤ ∫⁻ Γ, (∫⁻ t in Set.Ioo (0 : ℝ) 1, F (t, Γ)) ∂η := lintegral_mono_ae h_ae_le
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ Γ, F (t, Γ) ∂η := h_swap.symm
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t) :=
        h_slice_int.symm

/-- **Full hierarchy of QOT formulations**:
$$\mathrm{QOT}_{BB}(\mu_0, \mu_1) \le \mathrm{QOT}_S(\mu_0, \mu_1)
  = \mathrm{QOT}_D(\mu_0, \mu_1) \le \mathrm{QOT}_C(\mu_0, \mu_1)$$
for any velocity-convex, velocity-coercive Lagrangian `L` admitting an optimal travelling pair
family. -/
theorem qotBB_le_qotStatic_eq_qotDynamic_le_qotCompatibleBB {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hconv : IsVelocityConvexLagrangian L) (hcoerc : IsVelocityCoerciveLagrangian L)
    (hopt : HasOptimalTravellingPair L) (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotBB L μ₀ μ₁ ≤ qotStatic L μ₀ μ₁ ∧
      qotStatic L μ₀ μ₁ = qotDynamic L μ₀ μ₁ ∧
      qotStatic L μ₀ μ₁ ≤ qotCompatibleBB L μ₀ μ₁ :=
  ⟨qotBB_le_qotStatic hconv hcoerc hopt μ₀ μ₁,
    qotStatic_eq_qotDynamic hconv.isMeasurableLagrangian hopt μ₀ μ₁,
    qotStatic_le_qotCompatibleBB hconv.isMeasurableLagrangian μ₀ μ₁⟩

end QOTCompatibleBB

/-! ### Non-Vacuity on a Translating Two-Point Measure -/

section NonVacuity

/-- Explicit QOT-compatible BB flow on `ℝ` translating the non-Dirac two-point measure
`Measure.dirac 0 + Measure.dirac 1` at constant unit velocity `1`. -/
theorem isQOTCompatibleBBFlow_twoPoint_translation :
    let μ₀ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac 1
    let μ₁ : Measure ℝ := μ₀.map (· + 1)
    let π : ℝ → Measure (ℝ × ℝ) := fun t ↦ (μ₀.prod μ₀).map (· + t • ((1 : ℝ), (1 : ℝ)))
    IsQOTCompatibleBBFlow μ₀ μ₁ π (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) := by
  intro μ₀ μ₁ π
  have hμ₀ : IsFiniteMeasure μ₀ := by dsimp only [μ₀]; infer_instance
  have hce : TauCeti.IsContinuityEquation π (fun _ _ ↦ ((1 : ℝ), (1 : ℝ))) 0 1 :=
    TauCeti.isContinuityEquation_map_add_smul (μ₀.prod μ₀) ((1 : ℝ), (1 : ℝ)) 0 1
  let ν : ℝ → FiniteMeasure (ℝ × ℝ) := fun t ↦
    ⟨π t, Measure.isFiniteMeasure_map (μ₀.prod μ₀) (· + t • ((1 : ℝ), (1 : ℝ)))⟩
  have hν_cont : Continuous ν := by
    rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have hmap (t : ℝ) : (∫ p, f p ∂(ν t : Measure (ℝ × ℝ))) =
        ∫ p, f (p + t • ((1 : ℝ), (1 : ℝ))) ∂(μ₀.prod μ₀) := by
      have hm : Measurable fun p : ℝ × ℝ ↦ p + t • ((1 : ℝ), (1 : ℝ)) := by fun_prop
      exact integral_map hm.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [hmap]
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun t ↦ f.continuous.comp_aestronglyMeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun t ↦ .of_forall fun p ↦ f.norm_coe_le_norm _) (integrable_const _) ?_
    exact .of_forall fun p ↦ f.continuous.comp (continuous_const.add (continuous_id.smul
      continuous_const))
  have h0 : π 0 = μ₀.prod μ₀ := by
    have heq : (fun p : ℝ × ℝ ↦ p + (0 : ℝ) • ((1 : ℝ), (1 : ℝ))) = id := by
      ext p <;> simp
    dsimp only [π]
    rw [heq, Measure.map_id]
  have h1 : π 1 = μ₁.prod μ₁ := by
    have heq : (fun p : ℝ × ℝ ↦ p + (1 : ℝ) • ((1 : ℝ), (1 : ℝ))) =
        Prod.map (· + 1) (· + 1) := by
      ext p <;> simp
    have hm : Measurable (· + (1 : ℝ)) := by fun_prop
    rw [show π 1 = (μ₀.prod μ₀).map (fun p : ℝ × ℝ ↦ p + (1 : ℝ) • ((1 : ℝ), (1 : ℝ))) from rfl,
      heq, ← Measure.map_prod_map μ₀ μ₀ hm hm]
  have hadm : IsAdmissibleBBFlow μ₀ μ₁ π (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) :=
    ⟨hce, ⟨ν, hν_cont.continuousOn, fun _ _ ↦ rfl⟩, h0, h1⟩
  refine ⟨hadm, ?_⟩
  let pathOf : ℝ × ℝ → C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) := fun p ↦
    ⟨fun t ↦ p + (t : ℝ) • ((1 : ℝ), (1 : ℝ)), by fun_prop⟩
  have hpathOf : Measurable pathOf := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    dsimp only [pathOf, ContinuousMap.coe_mk]
    exact Continuous.measurable (by fun_prop)
  let η : Measure C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) := (μ₀.prod μ₀).map pathOf
  let γ : Measure (ℝ × ℝ) := μ₀.map (fun x : ℝ ↦ (x, x + 1))
  have hγ : TauCeti.IsCoupling γ μ₀ μ₁ := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      change μ₀.map id = μ₀
      exact Measure.map_id
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      rfl
  refine ⟨η, γ, hγ, ?_, ?_, ?_⟩
  · intro t ht
    rw [Measure.map_map
      (ContinuousMap.measurable_eval (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)) hpathOf]
    rfl
  · dsimp only
    let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
    have hend_meas : Measurable fun Γ : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) ↦
        (((Γ t₀).1, (Γ t₁).1), ((Γ t₀).2, (Γ t₁).2)) :=
      ((ContinuousMap.measurable_eval t₀).fst.prodMk
        (ContinuousMap.measurable_eval t₁).fst).prodMk
        ((ContinuousMap.measurable_eval t₀).snd.prodMk
          (ContinuousMap.measurable_eval t₁).snd)
    rw [show η = (μ₀.prod μ₀).map pathOf from rfl, Measure.map_map hend_meas hpathOf,
      Function.comp_def]
    have hcomp :
        (fun p : ℝ × ℝ ↦
            (((pathOf p t₀).1, (pathOf p t₁).1), ((pathOf p t₀).2, (pathOf p t₁).2))) =
          Prod.map (fun x : ℝ ↦ (x, x + 1)) (fun x : ℝ ↦ (x, x + 1)) := by
      ext p <;> simp [pathOf, t₀, t₁]
    rw [hcomp, ← Measure.map_prod_map μ₀ μ₀ (by fun_prop) (by fun_prop)]
  · let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    let S : Set C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) :=
      {Γ | ∀ t : Set.Icc (0 : ℝ) 1, Γ t = Γ t₀ + (t : ℝ) • ((1 : ℝ), (1 : ℝ))}
    have hS_closed : IsClosed S := by
      have heq : S = ⋂ t : Set.Icc (0 : ℝ) 1,
          {Γ : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) |
            Γ t = Γ t₀ + (t : ℝ) • ((1 : ℝ), (1 : ℝ))} := by
        ext Γ; simp [S]
      rw [heq]
      refine isClosed_iInter fun t ↦ ?_
      exact isClosed_eq (Continuous.eval_const continuous_id t)
        ((Continuous.eval_const continuous_id t₀).add continuous_const)
    have hηS : ∀ᵐ Γ ∂η, Γ ∈ S := by
      rw [ae_iff]
      change η Sᶜ = 0
      rw [Measure.map_apply hpathOf hS_closed.measurableSet.compl]
      have hpre : pathOf ⁻¹' Sᶜ = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not, S]
        intro t
        simp [pathOf, t₀]
      rw [hpre, measure_empty]
    filter_upwards [hηS] with Γ hΓ
    refine ⟨fun t ↦ (Γ t₀).1 + t, fun t ↦ (Γ t₀).2 + t,
      contDiff_const.add contDiff_id, contDiff_const.add contDiff_id, ?_, ?_⟩
    · intro t ht
      have hpt := hΓ ⟨t, ht⟩
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_one] at hpt
      exact Prod.ext hpt.1 hpt.2
    · intro t _
      exact ⟨by simp, by simp⟩

/-- Existence of a QOT-compatible BB flow between a non-Dirac two-point measure on `ℝ` and its
unit translate. -/
theorem exists_isQOTCompatibleBBFlow_twoPoint_translation :
    let μ₀ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac 1
    let μ₁ : Measure ℝ := μ₀.map (· + 1)
    ∃ π u₁ u₂, IsQOTCompatibleBBFlow μ₀ μ₁ π u₁ u₂ :=
  ⟨_, _, _, isQOTCompatibleBBFlow_twoPoint_translation⟩

/-- Finiteness of `qotCompatibleBB L μ₀ μ₁` for the translating two-point measure and the
kinetic-plus-quadratic-interaction Lagrangian
`L t x y v₁ v₂ = ENNReal.ofReal ((1 / 2) * (v₁ ^ 2 + v₂ ^ 2) + (x - y) ^ 2)`. -/
theorem qotCompatibleBB_kinetic_twoPoint_translation_lt_top :
    let μ₀ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac 1
    let μ₁ : Measure ℝ := μ₀.map (· + 1)
    let L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun _ x y v₁ v₂ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) + (x - y) ^ 2)
    qotCompatibleBB L μ₀ μ₁ < ∞ := by
  intro μ₀ μ₁ L
  have hflow := isQOTCompatibleBBFlow_twoPoint_translation
  refine (qotCompatibleBB_le hflow).trans_lt ?_
  have hμ₀ : IsFiniteMeasure μ₀ := by dsimp only [μ₀]; infer_instance
  have hslice (t : ℝ) :
      (∫⁻ p, L t p.1 p.2 1 1 ∂((μ₀.prod μ₀).map (· + t • ((1 : ℝ), (1 : ℝ))))) = 6 := by
    have hm : Measurable fun p : ℝ × ℝ ↦ p + t • ((1 : ℝ), (1 : ℝ)) := by fun_prop
    have hL_meas : Measurable fun p : ℝ × ℝ ↦ L t p.1 p.2 1 1 := by
      dsimp only [L]
      fun_prop
    rw [lintegral_map hL_meas hm]
    have heq : (fun p : ℝ × ℝ ↦ L t (p + t • ((1 : ℝ), (1 : ℝ))).1
        (p + t • ((1 : ℝ), (1 : ℝ))).2 1 1) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 + (p.1 - p.2) ^ 2) := by
      ext p
      simp only [L, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one]
      ring_nf
    rw [heq, lintegral_prod _ (by fun_prop)]
    simp only [μ₀, lintegral_add_measure, lintegral_dirac]
    norm_num
  have hint :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ p, L t p.1 p.2 1 1 ∂((μ₀.prod μ₀).map (· + t • ((1 : ℝ), (1 : ℝ))))) = 6 := by
    simp_rw [hslice]
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  rw [hint]
  exact ENNReal.natCast_lt_top 6

end NonVacuity

end Papers.arxiv_2609_20008
