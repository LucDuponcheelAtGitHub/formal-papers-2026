module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2601_01343.PrimalWellPosedness

import PaperLib.Analysis.Sobolev.WkpReflexive
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Lagrangian, Dual Smoothness, Lemma 2 (Concavity), and Unconditional Strong Duality

Formalizes the Lagrangian dual of `(\ref{std})` on the Hilbert space
`DualSpace a b := WithLp 2 (L²(a, b) × L²(a, b))`, proving Lemma 2 (`main.tex:247–249`),
exact dual differentiability and `L`-smoothness `(\ref{grad})`, and unconditional zero duality
gap via the Hilbert Fenchel–Moreau theorem:

- `DualSpace`, `nonnegCone`: dual Hilbert space and closed convex nonnegative orthant `λ, μ ≥ 0`.
- `VariationalBaseline.lagrangian`, `VariationalBaseline.dualSubproblemSol`,
  `VariationalBaseline.dualFun`, `VariationalBaseline.dualGrad`: Lagrangian `(\ref{proposal})`,
  unconstrained clamped subproblem minimizer `g(λ, μ)`, dual objective `G(λ, μ)`, and dual
  gradient `(g(λ, μ) - f, -g(λ, μ))` `(\ref{grad})`.
- Exact quadratic identity `dualFun_sub_sub_inner_dualGrad`:
  `G(z₂) - G(z₁) - ⟪∇G(z₁), z₂ - z₁⟫ = -B(g₁ - g₂, g₁ - g₂)`, yielding global concavity
  `concaveOn_dualFun` (`Lemma 2`) and global `L`-smoothness `hasLipschitzGrad_neg_dualFun` with
  explicit constant `dualSmoothnessConst = α₀⁻¹ * ((b - a) / π) ^ 4`.
- **Unconditional strong duality (`strongDuality_dualFun`)**: Fenchel–Moreau on the perturbation
  function proves `sSup (G '' nonnegCone) = P.primalObj P.primalMinimizer` without assuming a
  strict interior Slater point.

## Main declarations

* `Papers.arxiv_2601_01343.DualSpace`, `Papers.arxiv_2601_01343.nonnegCone`: dual Hilbert
  carrier and nonnegative multiplier cone.
* `Papers.arxiv_2601_01343.VariationalBaseline.lagrangian`,
  `Papers.arxiv_2601_01343.VariationalBaseline.dualFun`,
  `Papers.arxiv_2601_01343.VariationalBaseline.dualGrad`: Lagrangian, dual objective, and
  dual gradient.
* `Papers.arxiv_2601_01343.VariationalBaseline.concaveOn_dualFun`,
  `Papers.arxiv_2601_01343.VariationalBaseline.hasLipschitzGrad_neg_dualFun`: Lemma 2 concavity
  and global `L`-Lipschitz gradient smoothness.
* `Papers.arxiv_2601_01343.VariationalBaseline.strongDuality_dualFun`: unconditional zero
  duality gap `sSup (G '' nonnegCone) = O(g*)`.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eq. `(\ref{proposal})` (lines 151–169): `VariationalBaseline.lagrangian`.
  * Lemma 2 (lines 247–249): `concaveOn_dualFun`, `strongDuality_dualFun`.
  * Eq. `(\ref{grad})` (lines 332–335): `dualGrad`, `hasLipschitzGrad_neg_dualFun`.
* `ex_supplement.tex`:
  * Section 2.2 (`\label{Proof_of_dual}`, lines 114–127): `concaveOn_dualFun`.
  * Section 2.3 (lines 129–178): `strongDuality_dualFun`.

## Formalization Notes

None. Strong duality (zero duality gap) is proved unconditionally (without requiring a strict
interior Slater point or an `L²` dual maximizer).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

/-! ### Dual Hilbert space `L²(a, b) × L²(a, b)` and nonnegative cone -/

section DualCone

/-- Dual multiplier Hilbert space `L²(a, b) × L²(a, b)` equipped with the `L²` product inner
product `⟪(λ₁, μ₁), (λ₂, μ₂)⟫ = ⟪λ₁, λ₂⟫ + ⟪μ₁, μ₂⟫`. -/
abbrev DualSpace (a b : ℝ) : Type :=
  WithLp 2 (L2Interval a b × L2Interval a b)

/-- Constructor for `DualSpace a b` from a multiplier pair `(l, m)`. -/
def dualMk {a b : ℝ} (l m : L2Interval a b) : DualSpace a b :=
  WithLp.toLp 2 (l, m)

/-- Defining formula for `dualMk`. -/
theorem dualMk_def {a b : ℝ} (l m : L2Interval a b) :
    dualMk l m = WithLp.toLp 2 (l, m) :=
  rfl

/-- Component projection of `dualMk`. -/
@[simp]
theorem ofLp_dualMk {a b : ℝ} (l m : L2Interval a b) :
    WithLp.ofLp (dualMk l m) = (l, m) :=
  rfl

/-- Nonnegative multiplier cone `{z = (λ, μ) ∈ L²(a, b) × L²(a, b) | 0 ≤ λ ∧ 0 ≤ μ}`. -/
def nonnegCone (a b : ℝ) : Set (DualSpace a b) :=
  {z | 0 ≤ (WithLp.ofLp z).1 ∧ 0 ≤ (WithLp.ofLp z).2}

/-- Membership characterization for `nonnegCone`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {a b : ℝ} {z : DualSpace a b} :
    z ∈ nonnegCone a b ↔ 0 ≤ (WithLp.ofLp z).1 ∧ 0 ≤ (WithLp.ofLp z).2 :=
  Iff.rfl

/-- Nonemptiness of `nonnegCone a b` (witnessed by `0`). -/
theorem nonempty_nonnegCone (a b : ℝ) : (nonnegCone a b).Nonempty :=
  ⟨0, le_rfl, le_rfl⟩

private lemma add_smul_nonneg_l2 {a b : ℝ} {u v : L2Interval a b} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ s • u + t • v := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_add (s • u) (t • v), Lp.coeFn_smul s u, Lp.coeFn_smul t v,
    (Lp.coeFn_nonneg _).mpr hu, (Lp.coeFn_nonneg _).mpr hv] with x ha hs1 hs2 h1 h2
  rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg hs h1) (mul_nonneg ht h2)

/-- Convexity of `nonnegCone a b`. -/
theorem convex_nonnegCone (a b : ℝ) : Convex ℝ (nonnegCone a b) := by
  intro z₁ hz₁ z₂ hz₂ s t hs ht _
  rw [mem_nonnegCone_iff] at hz₁ hz₂ ⊢
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd]
  exact ⟨add_smul_nonneg_l2 hs ht hz₁.1 hz₂.1, add_smul_nonneg_l2 hs ht hz₁.2 hz₂.2⟩

/-- Norm-closedness of `nonnegCone a b`. -/
theorem isClosed_nonnegCone (a b : ℝ) : IsClosed (nonnegCone a b) := by
  have hcont1 : Continuous (fun z : DualSpace a b ↦ (WithLp.ofLp z).1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2)
      (α := L2Interval a b) (β := L2Interval a b))
  have hcont2 : Continuous (fun z : DualSpace a b ↦ (WithLp.ofLp z).2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp (p := 2)
      (α := L2Interval a b) (β := L2Interval a b))
  have heq : nonnegCone a b =
      (fun z ↦ (WithLp.ofLp z).1) ⁻¹' Ici 0 ∩ (fun z ↦ (WithLp.ofLp z).2) ⁻¹' Ici 0 := rfl
  rw [heq]
  exact (isClosed_Ici.preimage hcont1).inter (isClosed_Ici.preimage hcont2)

/-- Metric completeness of `nonnegCone a b`. -/
theorem isComplete_nonnegCone (a b : ℝ) : IsComplete (nonnegCone a b) :=
  (isClosed_nonnegCone a b).isComplete

lemma inner_nonneg_of_nonneg {a b : ℝ} {u v : L2Interval a b} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ ⟪u, v⟫ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg u).2 hu, (Lp.coeFn_nonneg v).2 hv] with x hxu hxv
  rw [RCLike.inner_apply, conj_trivial]
  exact mul_nonneg hxv hxu

lemma inner_le_inner_of_nonneg {a b : ℝ} {u₁ u₂ v : L2Interval a b} (h : u₁ ≤ u₂) (hv : 0 ≤ v) :
    ⟪u₁, v⟫ ≤ ⟪u₂, v⟫ := by
  have h0 : 0 ≤ ⟪u₂ - u₁, v⟫ := inner_nonneg_of_nonneg (sub_nonneg.2 h) hv
  rw [inner_sub_left] at h0
  linarith

end DualCone

namespace VariationalBaseline

section DualAndSmoothness

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- Effective linear force `β - λ + μ ∈ L²(a, b)` entering the Lagrangian quadratic subproblem. -/
def dualTilt (z : DualSpace a b) : L2Interval a b :=
  P.β - (WithLp.ofLp z).1 + (WithLp.ofLp z).2

/-- Defining formula for `dualTilt`. -/
theorem dualTilt_def (z : DualSpace a b) :
    P.dualTilt z = P.β - (WithLp.ofLp z).1 + (WithLp.ofLp z).2 :=
  rfl

/-- Lagrangian functional `(\ref{proposal})`:
`L(g, λ, μ) = O(g) + ⟪λ, g - f⟫ - ⟪μ, g⟫`. -/
def lagrangian (g : H2Interval a b) (z : DualSpace a b) : ℝ :=
  P.primalObj g + ⟪(WithLp.ofLp z).1, h2ValL a b g - P.f⟫ - ⟪(WithLp.ofLp z).2, h2ValL a b g⟫

/-- Defining formula for `lagrangian`. -/
theorem lagrangian_def (g : H2Interval a b) (z : DualSpace a b) :
    P.lagrangian g z =
      P.primalObj g + ⟪(WithLp.ofLp z).1, h2ValL a b g - P.f⟫ - ⟪(WithLp.ofLp z).2, h2ValL a b g⟫ :=
  rfl

/-- Defining expansion of `lagrangian` into `clampedQuadratic (dualTilt z)`. -/
theorem lagrangian_eq_clampedQuadratic (g : H2Interval a b) (z : DualSpace a b) :
    P.lagrangian g z = P.clampedQuadratic (P.dualTilt z) g - ⟪(WithLp.ofLp z).1, P.f⟫ := by
  simp only [lagrangian, primalObj_def, clampedQuadratic_def, dualTilt]
  rw [inner_sub_right, inner_add_left, inner_sub_left]
  ring

/-- Weak saddle bound on `P.feasibleSet × nonnegCone a b`: `L(g, z) ≤ O(g)`. -/
theorem lagrangian_le_primalObj_of_feasible {g : H2Interval a b} (hg : g ∈ P.feasibleSet)
    {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    P.lagrangian g z ≤ P.primalObj g := by
  rw [mem_feasibleSet_iff] at hg
  rw [mem_nonnegCone_iff] at hz
  have h1 : ⟪(WithLp.ofLp z).1, P.f - h2ValL a b g⟫ ≥ 0 :=
    inner_nonneg_of_nonneg hz.1 (sub_nonneg.2 hg.2.2)
  have h2 : ⟪(WithLp.ofLp z).2, h2ValL a b g⟫ ≥ 0 :=
    inner_nonneg_of_nonneg hz.2 hg.2.1
  have h1' : ⟪(WithLp.ofLp z).1, h2ValL a b g - P.f⟫ ≤ 0 := by
    have heq : h2ValL a b g - P.f = -(P.f - h2ValL a b g) := by abel
    rw [heq, inner_neg_right]
    linarith
  dsimp only [lagrangian]
  linarith

/-- Unique primal response `g(λ, μ) = argmin_{g ∈ clampedSet} L(g, λ, μ)`. -/
def dualSubproblemSol (z : DualSpace a b) : H2Interval a b :=
  P.clampedQuadraticMin (P.dualTilt z)

/-- Defining formula for `dualSubproblemSol`. -/
theorem dualSubproblemSol_def (z : DualSpace a b) :
    P.dualSubproblemSol z = P.clampedQuadraticMin (P.dualTilt z) :=
  rfl

/-- Dual objective functional `G(λ, μ) = min_{g ∈ clampedSet} L(g, λ, μ)`. -/
def dualFun (z : DualSpace a b) : ℝ :=
  P.lagrangian (P.dualSubproblemSol z) z

/-- Defining formula for `dualFun`. -/
theorem dualFun_def (z : DualSpace a b) :
    P.dualFun z = P.lagrangian (P.dualSubproblemSol z) z :=
  rfl

/-- Explicit dual gradient `∇G(λ, μ) = (g(λ, μ) - f, -g(λ, μ))` (`(\ref{grad})`). -/
def dualGrad (z : DualSpace a b) : DualSpace a b :=
  WithLp.toLp 2 (h2ValL a b (P.dualSubproblemSol z) - P.f, -(h2ValL a b (P.dualSubproblemSol z)))

/-- Defining formula for `dualGrad`. -/
theorem dualGrad_def (z : DualSpace a b) :
    P.dualGrad z =
      WithLp.toLp 2
        (h2ValL a b (P.dualSubproblemSol z) - P.f, -(h2ValL a b (P.dualSubproblemSol z))) :=
  rfl

/-- Primal minimization property of `dualSubproblemSol z` for `lagrangian · z` over `clampedSet`. -/
theorem dualFun_le_lagrangian (z : DualSpace a b) {g : H2Interval a b}
    (hg : g ∈ clampedSet P.hab P.bc) :
    P.dualFun z ≤ P.lagrangian g z := by
  dsimp only [dualFun, dualSubproblemSol]
  rw [P.lagrangian_eq_clampedQuadratic, P.lagrangian_eq_clampedQuadratic]
  have hmin : P.clampedQuadratic (P.dualTilt z) (P.clampedQuadraticMin (P.dualTilt z)) ≤
      P.clampedQuadratic (P.dualTilt z) g :=
    P.isMinOn_clampedQuadraticMin (P.dualTilt z) hg
  linarith

/-- Weak duality bound: for every `z ∈ nonnegCone a b` and `g ∈ P.feasibleSet`,
`G(z) ≤ O(g)`. -/
theorem dualFun_le_primalObj {z : DualSpace a b} (hz : z ∈ nonnegCone a b)
    {g : H2Interval a b} (hg : g ∈ P.feasibleSet) :
    P.dualFun z ≤ P.primalObj g :=
  (P.dualFun_le_lagrangian z hg.1).trans (P.lagrangian_le_primalObj_of_feasible hg hz)

/-- Weak duality against the unique primal minimizer `P.primalMinimizer`. -/
theorem dualFun_le_primalMinimizer {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    P.dualFun z ≤ P.primalObj P.primalMinimizer :=
  P.dualFun_le_primalObj hz P.primalMinimizer_mem_feasibleSet

/-- **Exact second-order dual remainder identity**:
`G(z₂) - G(z₁) - ⟪∇G(z₁), z₂ - z₁⟫ = -B(g(z₁) - g(z₂), g(z₁) - g(z₂))`. -/
theorem dualFun_sub_sub_inner_dualGrad (z₁ z₂ : DualSpace a b) :
    P.dualFun z₂ - P.dualFun z₁ - ⟪P.dualGrad z₁, z₂ - z₁⟫ =
      -P.curvatureBilin (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂)
        (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂) := by
  set g₁ := P.dualSubproblemSol z₁
  set g₂ := P.dualSubproblemSol z₂
  have hinner : ⟪P.dualGrad z₁, z₂ - z₁⟫ = P.lagrangian g₁ z₂ - P.lagrangian g₁ z₁ := by
    rw [WithLp.prod_inner_apply]
    simp only [dualGrad, WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      inner_neg_left]
    change ⟪h2ValL a b g₁ - P.f, (WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1⟫ +
        -⟪h2ValL a b g₁, (WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2⟫ =
      P.lagrangian g₁ z₂ - P.lagrangian g₁ z₁
    have hc1 : ⟪h2ValL a b g₁ - P.f, (WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1⟫ =
        ⟪(WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1, h2ValL a b g₁ - P.f⟫ :=
      real_inner_comm _ _
    have hc2 : ⟪h2ValL a b g₁, (WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2⟫ =
        ⟪(WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2, h2ValL a b g₁⟫ :=
      real_inner_comm _ _
    rw [hc1, hc2, inner_sub_left, inner_sub_left]
    dsimp only [lagrangian]
    ring
  have hlag : P.lagrangian g₁ z₂ - P.lagrangian g₂ z₂ =
      P.curvatureBilin (g₁ - g₂) (g₁ - g₂) := by
    rw [P.lagrangian_eq_clampedQuadratic, P.lagrangian_eq_clampedQuadratic]
    have hdiff := P.clampedQuadratic_sub_min_eq (P.dualTilt z₂)
      (P.clampedQuadraticMin_mem_clampedSet (P.dualTilt z₁))
    change P.clampedQuadratic (P.dualTilt z₂) g₁ -
        P.clampedQuadratic (P.dualTilt z₂) (P.clampedQuadraticMin (P.dualTilt z₂)) =
      P.curvatureBilin (g₁ - P.clampedQuadraticMin (P.dualTilt z₂))
        (g₁ - P.clampedQuadraticMin (P.dualTilt z₂)) at hdiff
    change P.clampedQuadratic (P.dualTilt z₂) g₁ - ⟪(WithLp.ofLp z₂).1, P.f⟫ -
        (P.clampedQuadratic (P.dualTilt z₂) g₂ - ⟪(WithLp.ofLp z₂).1, P.f⟫) =
      P.curvatureBilin (g₁ - g₂) (g₁ - g₂)
    have hg₂ : g₂ = P.clampedQuadraticMin (P.dualTilt z₂) := rfl
    rw [← hg₂] at hdiff
    linarith
  dsimp only [dualFun]
  change P.lagrangian g₂ z₂ - P.lagrangian g₁ z₁ - ⟪P.dualGrad z₁, z₂ - z₁⟫ =
    -P.curvatureBilin (g₁ - g₂) (g₁ - g₂)
  linarith

/-- Tangent-hyperplane upper bound `G(z₂) ≤ G(z₁) + ⟪∇G(z₁), z₂ - z₁⟫`. -/
theorem dualFun_le_add_inner_dualGrad (z₁ z₂ : DualSpace a b) :
    P.dualFun z₂ ≤ P.dualFun z₁ + ⟪P.dualGrad z₁, z₂ - z₁⟫ := by
  have hid := P.dualFun_sub_sub_inner_dualGrad z₁ z₂
  have hnn := P.curvatureBilin_nonneg (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂)
  linarith

/-- **Lemma 2 (`main.tex:247–249`)**: `P.dualFun` is globally concave on
`DualSpace a b = L²(a, b) × L²(a, b)`. -/
theorem concaveOn_dualFun : ConcaveOn ℝ univ P.dualFun := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ s t hs ht hst ↦ ?_⟩
  let z : DualSpace a b := s • z₁ + t • z₂
  have h1 := P.dualFun_le_add_inner_dualGrad z z₁
  have h2 := P.dualFun_le_add_inner_dualGrad z z₂
  have hlin : s • (z₁ - z) + t • (z₂ - z) = 0 := by
    dsimp only [z]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul, sub_self]
  have hcomb : s * ⟪P.dualGrad z, z₁ - z⟫ + t * ⟪P.dualGrad z, z₂ - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
  have hm1 : s * P.dualFun z₁ ≤ s * (P.dualFun z + ⟪P.dualGrad z, z₁ - z⟫) :=
    mul_le_mul_of_nonneg_left h1 hs
  have hm2 : t * P.dualFun z₂ ≤ t * (P.dualFun z + ⟪P.dualGrad z, z₂ - z⟫) :=
    mul_le_mul_of_nonneg_left h2 ht
  simp only [smul_eq_mul]
  have hst_obj : (s + t) * P.dualFun z = P.dualFun z := by rw [hst, one_mul]
  linarith

/-- Explicit global smoothness constant `L_G = α₀⁻¹ * ((b - a) / π) ^ 4 > 0` for `dualFun`. -/
def dualSmoothnessConst : ℝ :=
  P.α₀⁻¹ * ((b - a) / Real.pi) ^ 4

/-- Defining formula for `dualSmoothnessConst`. -/
theorem dualSmoothnessConst_def :
    P.dualSmoothnessConst = P.α₀⁻¹ * ((b - a) / Real.pi) ^ 4 :=
  rfl

/-- Strict positivity of `dualSmoothnessConst`. -/
theorem dualSmoothnessConst_pos : 0 < P.dualSmoothnessConst := by
  have hba : 0 < b - a := sub_pos.2 P.hab
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα := P.hα₀
  dsimp only [dualSmoothnessConst]
  positivity

private lemma norm_dualTilt_sub_sq_le (z₁ z₂ : DualSpace a b) :
    ‖P.dualTilt z₁ - P.dualTilt z₂‖ ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
  have hsub : P.dualTilt z₁ - P.dualTilt z₂ =
      ((WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1) - ((WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2) := by
    dsimp only [dualTilt]
    abel
  have htri : ‖P.dualTilt z₁ - P.dualTilt z₂‖ ≤
      ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ + ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ := by
    rw [hsub]
    calc ‖((WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1) -
            ((WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2)‖
        ≤ ‖(WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1‖ +
            ‖(WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2‖ := norm_sub_le _ _
      _ = ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ +
            ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ := by
          rw [norm_sub_rev (WithLp.ofLp z₂).1, norm_sub_rev (WithLp.ofLp z₂).2]
  have hsq : ‖P.dualTilt z₁ - P.dualTilt z₂‖ ^ 2 ≤
      2 * (‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
        ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ -
      ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖)]
  have hprod : ‖z₁ - z₂‖ ^ 2 =
      ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
        ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]
  linarith

/-- Global `L_G`-Lipschitz continuity of `dualGrad` (`(\ref{grad})`). -/
theorem norm_dualGrad_sub_le (z₁ z₂ : DualSpace a b) :
    ‖P.dualGrad z₁ - P.dualGrad z₂‖ ≤ P.dualSmoothnessConst * ‖z₁ - z₂‖ := by
  have hsub : P.dualGrad z₁ - P.dualGrad z₂ =
      WithLp.toLp 2 (h2ValL a b (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂),
        -(h2ValL a b (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂))) := by
    apply (WithLp.equiv 2 (L2Interval a b × L2Interval a b)).injective
    simp only [WithLp.equiv_apply, WithLp.ofLp_sub, dualGrad, map_sub]
    ext1
    · dsimp only [Prod.fst_sub]; abel
    · dsimp only [Prod.snd_sub]; abel
  have hnorm_sq : ‖P.dualGrad z₁ - P.dualGrad z₂‖ ^ 2 =
      2 * ‖h2ValL a b (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂)‖ ^ 2 := by
    rw [hsub, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    ring
  have hlip := P.norm_h2ValL_clampedQuadraticMin_sub_le (P.dualTilt z₁) (P.dualTilt z₂)
  have hlip_sq : ‖h2ValL a b (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂)‖ ^ 2 ≤
      ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) ^ 2 * ‖P.dualTilt z₁ - P.dualTilt z₂‖ ^ 2 := by
    change ‖h2ValL a b (P.clampedQuadraticMin (P.dualTilt z₁) -
        P.clampedQuadraticMin (P.dualTilt z₂))‖ ^ 2 ≤ _
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    simpa only [mul_pow] using hpow
  have htilt := P.norm_dualTilt_sub_sq_le z₁ z₂
  have hbound : ‖P.dualGrad z₁ - P.dualGrad z₂‖ ^ 2 ≤
      (P.dualSmoothnessConst * ‖z₁ - z₂‖) ^ 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hba : 0 ≤ b - a := (sub_pos.2 P.hab).le
    have hα : 0 < P.α₀ := P.hα₀
    have hcoeff : 2 * ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) ^ 2 * 2 =
        P.dualSmoothnessConst ^ 2 := by
      dsimp only [dualSmoothnessConst]
      field_simp [P.hα₀.ne']
    have hpos_coef : 0 ≤ 2 * ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left htilt hpos_coef
    nlinarith
  have hrhs_nn : 0 ≤ P.dualSmoothnessConst * ‖z₁ - z₂‖ :=
    mul_nonneg P.dualSmoothnessConst_pos.le (norm_nonneg _)
  nlinarith [norm_nonneg (P.dualGrad z₁ - P.dualGrad z₂)]

/-- Quadratic curvature upper bound `B(g(z₁) - g(z₂), g(z₁) - g(z₂)) ≤ (L_G / 2) * ‖z₁ - z₂‖²`. -/
theorem curvatureBilin_dualSubproblemSol_sub_le (z₁ z₂ : DualSpace a b) :
    P.curvatureBilin (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂)
        (P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂) ≤
      P.dualSmoothnessConst / 2 * ‖z₁ - z₂‖ ^ 2 := by
  set d := P.dualSubproblemSol z₁ - P.dualSubproblemSol z₂
  have hid : 2 * P.curvatureBilin d d = ⟪P.dualTilt z₁ - P.dualTilt z₂, h2ValL a b d⟫ :=
    P.two_mul_curvatureBilin_clampedQuadraticMin_sub (P.dualTilt z₁) (P.dualTilt z₂)
  have hcs : ⟪P.dualTilt z₁ - P.dualTilt z₂, h2ValL a b d⟫ ≤
      ‖P.dualTilt z₁ - P.dualTilt z₂‖ * ‖h2ValL a b d‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hlip : ‖h2ValL a b d‖ ≤
      (2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4 * ‖P.dualTilt z₁ - P.dualTilt z₂‖ :=
    P.norm_h2ValL_clampedQuadraticMin_sub_le (P.dualTilt z₁) (P.dualTilt z₂)
  have htilt := P.norm_dualTilt_sub_sq_le z₁ z₂
  have hbd1 : 2 * P.curvatureBilin d d ≤
      ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) * ‖P.dualTilt z₁ - P.dualTilt z₂‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlip (norm_nonneg (P.dualTilt z₁ - P.dualTilt z₂))
    nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hba : 0 ≤ b - a := (sub_pos.2 P.hab).le
  have hα : 0 < P.α₀ := P.hα₀
  have hpos_coef : 0 ≤ (2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4 := by positivity
  have hbd2 : ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) * ‖P.dualTilt z₁ - P.dualTilt z₂‖ ^ 2 ≤
      ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) * (2 * ‖z₁ - z₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left htilt hpos_coef
  have heq : ((2 * P.α₀)⁻¹ * ((b - a) / Real.pi) ^ 4) * (2 * ‖z₁ - z₂‖ ^ 2) =
      2 * (P.dualSmoothnessConst / 2 * ‖z₁ - z₂‖ ^ 2) := by
    dsimp only [dualSmoothnessConst]
    field_simp [P.hα₀.ne']
  linarith

/-- Global Fréchet differentiability of `P.dualFun` with Hilbert gradient `P.dualGrad`. -/
theorem hasFDerivAt_dualFun (z : DualSpace a b) :
    HasFDerivAt P.dualFun (innerSL ℝ (P.dualGrad z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  set L : ℝ := P.dualSmoothnessConst
  have hL : 0 < L := P.dualSmoothnessConst_pos
  have hδ : 0 < 2 * c / L := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : DualSpace a b) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hid := P.dualFun_sub_sub_inner_dualGrad z (z + h)
  rw [add_sub_cancel_left] at hid
  have hquad := P.curvatureBilin_dualSubproblemSol_sub_le z (z + h)
  have hnn := P.curvatureBilin_nonneg (P.dualSubproblemSol z - P.dualSubproblemSol (z + h))
  rw [sub_add_cancel_left, norm_neg] at hquad
  have hdiff : P.dualFun (z + h) - P.dualFun z - (innerSL ℝ (P.dualGrad z)) h =
      -P.curvatureBilin (P.dualSubproblemSol z - P.dualSubproblemSol (z + h))
        (P.dualSubproblemSol z - P.dualSubproblemSol (z + h)) := by
    simpa only [innerSL_apply_apply] using hid
  rw [hdiff, norm_neg, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hL2 : L / 2 * ‖h‖ ≤ c := by
    calc L / 2 * ‖h‖ ≤ L / 2 * (2 * c / L) := mul_le_mul_of_nonneg_left hh.le (by positivity)
      _ = c := by field_simp [hL.ne']
  calc P.curvatureBilin (P.dualSubproblemSol z - P.dualSubproblemSol (z + h))
          (P.dualSubproblemSol z - P.dualSubproblemSol (z + h))
      ≤ L / 2 * ‖h‖ ^ 2 := hquad
    _ = (L / 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hL2 (norm_nonneg h)

/-- Global `L_G`-smoothness (`TauCeti.HasLipschitzGrad`) of `-P.dualFun` with gradient
`-P.dualGrad` and explicit Lipschitz constant `P.dualSmoothnessConst`. -/
theorem hasLipschitzGrad_neg_dualFun :
    TauCeti.HasLipschitzGrad P.dualSmoothnessConst (-P.dualFun) (-P.dualGrad) := by
  refine ⟨P.dualSmoothnessConst_pos.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · simpa only [Pi.neg_apply, map_neg] using (P.hasFDerivAt_dualFun z).neg
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact P.norm_dualGrad_sub_le z₁ z₂

end DualAndSmoothness

section StrongDuality

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- Perturbed feasible set `{g ∈ clampedSet | g - f ≤ p₁ ∧ -g ≤ p₂}` for Fenchel–Moreau
duality. At `p = 0`, this coincides with `P.feasibleSet`. -/
def pertSet (p : DualSpace a b) : Set (H2Interval a b) :=
  clampedSet P.hab P.bc ∩
    {g | h2ValL a b g - P.f ≤ (WithLp.ofLp p).1 ∧ -(h2ValL a b g) ≤ (WithLp.ofLp p).2}

@[simp]
private lemma pertSet_zero : P.pertSet 0 = P.feasibleSet := by
  ext g
  simp only [pertSet, mem_inter_iff, Set.mem_ofPred_eq, WithLp.ofLp_zero, Prod.fst_zero,
    Prod.snd_zero, sub_nonpos, neg_nonpos]
  rw [mem_feasibleSet_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩

private lemma isClosed_pertSet (p : DualSpace a b) : IsClosed (P.pertSet p) := by
  refine (isClosed_clampedSet P.hab P.bc).inter ?_
  have heq : {g : H2Interval a b |
      h2ValL a b g - P.f ≤ (WithLp.ofLp p).1 ∧ -(h2ValL a b g) ≤ (WithLp.ofLp p).2} =
      (fun g ↦ h2ValL a b g - P.f) ⁻¹' Iic (WithLp.ofLp p).1 ∩
      (fun g ↦ -(h2ValL a b g)) ⁻¹' Iic (WithLp.ofLp p).2 := rfl
  rw [heq]
  exact (isClosed_Iic.preimage ((h2ValL a b).continuous.sub continuous_const)).inter
    (isClosed_Iic.preimage (h2ValL a b).continuous.neg)

private lemma convex_pertSet (p : DualSpace a b) : Convex ℝ (P.pertSet p) := by
  refine (convex_clampedSet P.hab P.bc).inter ?_
  intro g₁ hg₁ g₂ hg₂ s t hs ht hst
  have hlin : h2ValL a b (s • g₁ + t • g₂) = s • h2ValL a b g₁ + t • h2ValL a b g₂ := by
    rw [map_add, map_smul, map_smul]
  have h1 : h2ValL a b (s • g₁ + t • g₂) - P.f ≤ (WithLp.ofLp p).1 := by
    rw [hlin, ← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_sub (s • h2ValL a b g₁ + t • h2ValL a b g₂) P.f,
      Lp.coeFn_add (s • h2ValL a b g₁) (t • h2ValL a b g₂),
      Lp.coeFn_smul s (h2ValL a b g₁), Lp.coeFn_smul t (h2ValL a b g₂),
      (Lp.coeFn_le _ _).2 hg₁.1, (Lp.coeFn_le _ _).2 hg₂.1,
      Lp.coeFn_sub (h2ValL a b g₁) P.f, Lp.coeFn_sub (h2ValL a b g₂) P.f] with
        x hsub hadd hs1 hs2 hle1 hle2 hsub1 hsub2
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rw [hsub1, Pi.sub_apply] at hle1
    rw [hsub2, Pi.sub_apply] at hle2
    have hmul : s * (h2ValL a b g₁ x - P.f x) + t * (h2ValL a b g₂ x - P.f x) ≤
        s * (WithLp.ofLp p).1 x + t * (WithLp.ofLp p).1 x :=
      add_le_add (mul_le_mul_of_nonneg_left hle1 hs) (mul_le_mul_of_nonneg_left hle2 ht)
    have hcomb1 : s * (WithLp.ofLp p).1 x + t * (WithLp.ofLp p).1 x = (WithLp.ofLp p).1 x := by
      linear_combination (WithLp.ofLp p).1 x * hst
    have hcomb2 : s * P.f x + t * P.f x = P.f x := by linear_combination P.f x * hst
    linarith
  have h2 : -(h2ValL a b (s • g₁ + t • g₂)) ≤ (WithLp.ofLp p).2 := by
    rw [hlin, ← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_neg (s • h2ValL a b g₁ + t • h2ValL a b g₂),
      Lp.coeFn_add (s • h2ValL a b g₁) (t • h2ValL a b g₂),
      Lp.coeFn_smul s (h2ValL a b g₁), Lp.coeFn_smul t (h2ValL a b g₂),
      (Lp.coeFn_le _ _).2 hg₁.2, (Lp.coeFn_le _ _).2 hg₂.2,
      Lp.coeFn_neg (h2ValL a b g₁), Lp.coeFn_neg (h2ValL a b g₂)] with
        x hneg hadd hs1 hs2 hle1 hle2 hneg1 hneg2
    rw [hneg, Pi.neg_apply, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rw [hneg1, Pi.neg_apply] at hle1
    rw [hneg2, Pi.neg_apply] at hle2
    have hmul : s * -(h2ValL a b g₁ x) + t * -(h2ValL a b g₂ x) ≤
        s * (WithLp.ofLp p).2 x + t * (WithLp.ofLp p).2 x :=
      add_le_add (mul_le_mul_of_nonneg_left hle1 hs) (mul_le_mul_of_nonneg_left hle2 ht)
    have hcomb : s * (WithLp.ofLp p).2 x + t * (WithLp.ofLp p).2 x = (WithLp.ofLp p).2 x := by
      linear_combination (WithLp.ofLp p).2 x * hst
    linarith
  exact ⟨h1, h2⟩

/-- Perturbation optimal value function `φ(p) = inf_{g ∈ pertSet p} O(g)` in `EReal`. -/
def pertValue (p : DualSpace a b) : EReal :=
  sInf ((fun g ↦ (P.primalObj g : EReal)) '' P.pertSet p)

private lemma exists_min_pertSet {p : DualSpace a b} (hne : (P.pertSet p).Nonempty) :
    ∃ g ∈ P.pertSet p, IsMinOn P.primalObj (P.pertSet p) g ∧
      P.pertValue p = (P.primalObj g : EReal) := by
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (H2Interval a b)) :=
    TauCeti.Wkp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num) 2
  have hcoerc : TauCeti.IsNormCoerciveOn (fun g ↦ (P.primalObj g : EReal)) (P.pertSet p) := by
    rw [TauCeti.isNormCoerciveOn_iff]
    intro t
    have hsub := TauCeti.isNormCoerciveOn_iff.mp
      (P.isNormCoerciveOn_clampedQuadratic_clampedSet P.β) t
    exact hsub.subset fun g hg ↦ ⟨hg.1.1, hg.2⟩
  have hstrict : StrictConvexOn ℝ (P.pertSet p) P.primalObj :=
    P.strictConvexOn_primalObj_clampedSet.subset Set.inter_subset_left (P.convex_pertSet p)
  obtain ⟨g, ⟨hg_mem, hmin⟩, -⟩ := TauCeti.existsUnique_isMinOn_of_strictConvexOn hsurj hne
    (P.isClosed_pertSet p) hstrict
    (P.continuous_primalObj.lowerSemicontinuous.lowerSemicontinuousOn (P.pertSet p))
    (Or.inr hcoerc)
  have hinf : P.pertValue p = (P.primalObj g : EReal) := by
    refine le_antisymm (sInf_le ⟨g, hg_mem, rfl⟩) (le_sInf fun y hy ↦ ?_)
    rcases hy with ⟨h, hh, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hmin hh)
  exact ⟨g, hg_mem, hmin, hinf⟩

private lemma pertValue_zero : P.pertValue 0 = (P.primalObj P.primalMinimizer : EReal) := by
  refine le_antisymm (sInf_le ⟨P.primalMinimizer, ?_, rfl⟩) (le_sInf fun y hy ↦ ?_)
  · rw [pertSet_zero]; exact P.primalMinimizer_mem_feasibleSet
  · rcases hy with ⟨h, hh, rfl⟩
    rw [pertSet_zero] at hh
    exact EReal.coe_le_coe_iff.2 (P.isMinOn_primalMinimizer hh)

private lemma pertValue_ne_bot (p : DualSpace a b) : P.pertValue p ≠ ⊥ := by
  obtain ⟨A, B, hA, hbd⟩ := P.norm_coercivity_lower_bound_clampedQuadratic P.β
  have hge : ((-B : ℝ) : EReal) ≤ P.pertValue p := by
    refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨g, hg, rfl⟩
    refine EReal.coe_le_coe_iff.2 ?_
    have h0 := hbd g hg.1
    rw [← P.primalObj_eq_clampedQuadratic] at h0
    have hsq : 0 ≤ A * ‖g‖ ^ 2 := mul_nonneg hA.le (sq_nonneg _)
    linarith
  intro hbot
  rw [hbot] at hge
  exact not_le_of_gt (EReal.bot_lt_coe (-B)) hge

private lemma convex_epigraph_pertValue :
    Convex ℝ {q : DualSpace a b × ℝ | P.pertValue q.1 ≤ (q.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ s t hs ht hst
  change P.pertValue q₁.1 ≤ (q₁.2 : EReal) at hq₁
  change P.pertValue q₂.1 ≤ (q₂.2 : EReal) at hq₂
  change P.pertValue (s • q₁.1 + t • q₂.1) ≤ ((s * q₁.2 + t * q₂.2 : ℝ) : EReal)
  have hne1 : (P.pertSet q₁.1).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have htop : P.pertValue q₁.1 = ⊤ := by simp [pertValue, hemp]
    rw [htop] at hq₁
    exact not_le_of_gt (EReal.coe_lt_top q₁.2) hq₁
  have hne2 : (P.pertSet q₂.1).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have htop : P.pertValue q₂.1 = ⊤ := by simp [pertValue, hemp]
    rw [htop] at hq₂
    exact not_le_of_gt (EReal.coe_lt_top q₂.2) hq₂
  obtain ⟨g₁, hg₁, -, hv1⟩ := P.exists_min_pertSet hne1
  obtain ⟨g₂, hg₂, -, hv2⟩ := P.exists_min_pertSet hne2
  have hle1 : P.primalObj g₁ ≤ q₁.2 := EReal.coe_le_coe_iff.1 (hv1 ▸ hq₁)
  have hle2 : P.primalObj g₂ ≤ q₂.2 := EReal.coe_le_coe_iff.1 (hv2 ▸ hq₂)
  have hg_mem : s • g₁ + t • g₂ ∈ P.pertSet (s • q₁.1 + t • q₂.1) := by
    refine ⟨(convex_clampedSet P.hab P.bc) hg₁.1 hg₂.1 hs ht hst, ?_, ?_⟩
    · have hlin : h2ValL a b (s • g₁ + t • g₂) = s • h2ValL a b g₁ + t • h2ValL a b g₂ := by
        rw [map_add, map_smul, map_smul]
      rw [hlin, ← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_sub (s • h2ValL a b g₁ + t • h2ValL a b g₂) P.f,
        Lp.coeFn_add (s • h2ValL a b g₁) (t • h2ValL a b g₂),
        Lp.coeFn_smul s (h2ValL a b g₁), Lp.coeFn_smul t (h2ValL a b g₂),
        (Lp.coeFn_le _ _).2 hg₁.2.1, (Lp.coeFn_le _ _).2 hg₂.2.1,
        Lp.coeFn_sub (h2ValL a b g₁) P.f, Lp.coeFn_sub (h2ValL a b g₂) P.f,
        Lp.coeFn_add (s • (WithLp.ofLp q₁.1).1) (t • (WithLp.ofLp q₂.1).1),
        Lp.coeFn_smul s (WithLp.ofLp q₁.1).1, Lp.coeFn_smul t (WithLp.ofLp q₂.1).1] with
          x hsub hadd hs1 hs2 ha1 ha2 hsb1 hsb2 hpadd hps1 hps2
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst] at *
      rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hpadd, Pi.add_apply, hps1, hps2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      rw [hsb1, Pi.sub_apply] at ha1
      rw [hsb2, Pi.sub_apply] at ha2
      have hmul : s * (h2ValL a b g₁ x - P.f x) + t * (h2ValL a b g₂ x - P.f x) ≤
          s * (WithLp.ofLp q₁.1).1 x + t * (WithLp.ofLp q₂.1).1 x :=
        add_le_add (mul_le_mul_of_nonneg_left ha1 hs) (mul_le_mul_of_nonneg_left ha2 ht)
      have hf : s * P.f x + t * P.f x = P.f x := by linear_combination P.f x * hst
      linarith
    · have hlin : h2ValL a b (s • g₁ + t • g₂) = s • h2ValL a b g₁ + t • h2ValL a b g₂ := by
        rw [map_add, map_smul, map_smul]
      rw [hlin, ← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_neg (s • h2ValL a b g₁ + t • h2ValL a b g₂),
        Lp.coeFn_add (s • h2ValL a b g₁) (t • h2ValL a b g₂),
        Lp.coeFn_smul s (h2ValL a b g₁), Lp.coeFn_smul t (h2ValL a b g₂),
        (Lp.coeFn_le _ _).2 hg₁.2.2, (Lp.coeFn_le _ _).2 hg₂.2.2,
        Lp.coeFn_neg (h2ValL a b g₁), Lp.coeFn_neg (h2ValL a b g₂),
        Lp.coeFn_add (s • (WithLp.ofLp q₁.1).2) (t • (WithLp.ofLp q₂.1).2),
        Lp.coeFn_smul s (WithLp.ofLp q₁.1).2, Lp.coeFn_smul t (WithLp.ofLp q₂.1).2] with
          x hneg hadd hs1 hs2 ha1 ha2 hng1 hng2 hpadd hps1 hps2
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd] at *
      rw [hneg, Pi.neg_apply, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hpadd, Pi.add_apply, hps1, hps2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      rw [hng1, Pi.neg_apply] at ha1
      rw [hng2, Pi.neg_apply] at ha2
      have hmul : s * -(h2ValL a b g₁ x) + t * -(h2ValL a b g₂ x) ≤
          s * (WithLp.ofLp q₁.1).2 x + t * (WithLp.ofLp q₂.1).2 x :=
        add_le_add (mul_le_mul_of_nonneg_left ha1 hs) (mul_le_mul_of_nonneg_left ha2 ht)
      linarith
  have hobj := P.convexOn_primalObj.2 (mem_univ g₁) (mem_univ g₂) hs ht hst
  simp only [smul_eq_mul] at hobj
  dsimp only [pertValue]
  have hle_inf : P.pertValue (s • q₁.1 + t • q₂.1) ≤
      ((P.primalObj (s • g₁ + t • g₂) : ℝ) : EReal) :=
    sInf_le ⟨s • g₁ + t • g₂, hg_mem, rfl⟩
  refine hle_inf.trans (EReal.coe_le_coe_iff.2 ?_)
  have hst1 : s * P.primalObj g₁ ≤ s * q₁.2 := mul_le_mul_of_nonneg_left hle1 hs
  have hst2 : t * P.primalObj g₂ ≤ t * q₂.2 := mul_le_mul_of_nonneg_left hle2 ht
  linarith

private lemma inner_posPart_neg_eq_norm_sq (w : L2Interval a b) :
    ⟪w ⊔ 0, w⟫ = ‖w ⊔ 0‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sup w 0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx hz
  simp only [hx, Pi.sup_apply, hz, Pi.zero_apply, RCLike.inner_apply, conj_trivial]
  rcases le_or_gt (w x) 0 with hle | hgt
  · simp [max_eq_right hle]
  · simp [max_eq_left hgt.le]

private lemma smul_nonneg_l2 {c : ℝ} {u : L2Interval a b} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    0 ≤ c • u := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_smul c u, (Lp.coeFn_nonneg u).2 hu] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc h2

private lemma lowerSemicontinuous_pertValue : LowerSemicontinuous P.pertValue := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r using EReal.rec with
  | bot =>
    have hemp : P.pertValue ⁻¹' Iic ⊥ = ∅ := by
      ext p
      simp [P.pertValue_ne_bot p]
    rw [hemp]
    exact isClosed_empty
  | top =>
    have huniv : P.pertValue ⁻¹' Iic ⊤ = univ := by
      ext p
      simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hp
    change ∀ n, P.pertValue (u n) ≤ (r : EReal) at hu
    change P.pertValue p ≤ (r : EReal)
    have hne : ∀ n, (P.pertSet (u n)).Nonempty := by
      intro n
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have htop : P.pertValue (u n) = ⊤ := by simp [pertValue, hemp]
      have hnr := hu n
      rw [htop] at hnr
      exact not_le_of_gt (EReal.coe_lt_top r) hnr
    choose g hg_mem _ hg_val using fun n ↦ P.exists_min_pertSet (hne n)
    have hgr : ∀ n, P.primalObj (g n) ≤ r := fun n ↦
      EReal.coe_le_coe_iff.1 ((hg_val n) ▸ hu n)
    obtain ⟨A, B, hA, hbd⟩ := P.norm_coercivity_lower_bound_clampedQuadratic P.β
    have hbdd : Bornology.IsBounded (range g) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 0 (Real.sqrt ((r + B) / A)), fun _ ⟨n, hn⟩ ↦ ?_⟩
      subst hn
      rw [mem_closedBall_zero_iff]
      have h0 := hbd (g n) (hg_mem n).1
      rw [← P.primalObj_eq_clampedQuadratic] at h0
      have hAn : A * ‖g n‖ ^ 2 ≤ r + B := by linarith [hgr n]
      have hsq : ‖g n‖ ^ 2 ≤ (r + B) / A := (le_div_iff₀ hA).2 (by linarith)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact hsqrt.trans (le_max_right _ _)
    obtain ⟨g₀, φ, hφ, hlim⟩ :=
      TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace (by norm_num) (by norm_num) 2 hbdd
    have hg₀_clamped : g₀ ∈ clampedSet P.hab P.bc :=
      (TauCeti.isWeakSeqClosed_iff.1
        ((isClosed_clampedSet P.hab P.bc).isWeakSeqClosed_of_convex
          (convex_clampedSet P.hab P.bc)))
        (fun k ↦ (hg_mem (φ k)).1) hlim
    have hval_weak : Tendsto (fun k ↦ toWeakSpace ℝ (L2Interval a b) (h2ValL a b (g (φ k))))
        atTop (𝓝 (toWeakSpace ℝ (L2Interval a b) (h2ValL a b g₀))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
      intro ℓ
      exact hlim (ℓ.comp (h2ValL a b))
    have hp1_cont : Continuous (fun z : DualSpace a b ↦ (WithLp.ofLp z).1) :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2)
        (α := L2Interval a b) (β := L2Interval a b))
    have hp2_cont : Continuous (fun z : DualSpace a b ↦ (WithLp.ofLp z).2) :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp (p := 2)
        (α := L2Interval a b) (β := L2Interval a b))
    have hp1_lim : Tendsto (fun k ↦ (WithLp.ofLp (u (φ k))).1) atTop
        (𝓝 (WithLp.ofLp p).1) := (hp1_cont.tendsto p).comp (hp.comp hφ.tendsto_atTop)
    have hp2_lim : Tendsto (fun k ↦ (WithLp.ofLp (u (φ k))).2) atTop
        (𝓝 (WithLp.ofLp p).2) := (hp2_cont.tendsto p).comp (hp.comp hφ.tendsto_atTop)
    have hw_nonpos : ∀ (w : ℕ → L2Interval a b) (w₀ : L2Interval a b),
        Tendsto (fun k ↦ toWeakSpace ℝ (L2Interval a b) (w k)) atTop
          (𝓝 (toWeakSpace ℝ (L2Interval a b) w₀)) →
        (∀ k, w k ≤ 0) → w₀ ≤ 0 := by
      intro w w₀ hw_lim hw_le
      let pos : L2Interval a b := w₀ ⊔ 0
      have hpos_nn : 0 ≤ pos := le_sup_right
      have hle0 : ∀ k, ⟪pos, w k⟫ ≤ 0 := fun k ↦ by
        have h0 : 0 ≤ ⟪pos, -w k⟫ := inner_nonneg_of_nonneg hpos_nn (neg_nonneg.2 (hw_le k))
        rw [inner_neg_right] at h0
        linarith
      have hlim_in : Tendsto (fun k ↦ ⟪pos, w k⟫) atTop (𝓝 ⟪pos, w₀⟫) := by
        have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_lim) (innerSL ℝ pos)
        simpa only [Function.comp_apply, innerSL_apply_apply] using h1
      have hle_lim : ⟪pos, w₀⟫ ≤ 0 := le_of_tendsto hlim_in (Eventually.of_forall hle0)
      have hsq : ‖pos‖ ^ 2 ≤ 0 := by
        simpa only [pos, inner_posPart_neg_eq_norm_sq] using hle_lim
      have hpos0 : pos = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
      exact le_sup_left.trans_eq hpos0
    have hg₀_le1 : h2ValL a b g₀ - P.f ≤ (WithLp.ofLp p).1 := by
      have hweak1 : Tendsto (fun k ↦ toWeakSpace ℝ (L2Interval a b)
            (h2ValL a b (g (φ k)) - P.f - (WithLp.ofLp (u (φ k))).1)) atTop
          (𝓝 (toWeakSpace ℝ (L2Interval a b) (h2ValL a b g₀ - P.f - (WithLp.ofLp p).1))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hval_weak ⊢
        intro ℓ
        have h1 := hval_weak ℓ
        have h2 := (ℓ.continuous.tendsto (WithLp.ofLp p).1).comp hp1_lim
        simpa only [Function.comp_apply, map_sub] using (h1.sub tendsto_const_nhds).sub h2
      have hmem : ∀ k, h2ValL a b (g (φ k)) - P.f - (WithLp.ofLp (u (φ k))).1 ≤ 0 :=
        fun k ↦ sub_nonpos.2 (hg_mem (φ k)).2.1
      exact sub_nonpos.1 (hw_nonpos _ _ hweak1 hmem)
    have hg₀_le2 : -(h2ValL a b g₀) ≤ (WithLp.ofLp p).2 := by
      have hweak2 : Tendsto (fun k ↦ toWeakSpace ℝ (L2Interval a b)
            (-(h2ValL a b (g (φ k))) - (WithLp.ofLp (u (φ k))).2)) atTop
          (𝓝 (toWeakSpace ℝ (L2Interval a b) (-(h2ValL a b g₀) - (WithLp.ofLp p).2))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hval_weak ⊢
        intro ℓ
        have h1 := (hval_weak ℓ).neg
        have h2 := (ℓ.continuous.tendsto (WithLp.ofLp p).2).comp hp2_lim
        simpa only [Function.comp_apply, map_sub, map_neg] using h1.sub h2
      have hmem : ∀ k, -(h2ValL a b (g (φ k))) - (WithLp.ofLp (u (φ k))).2 ≤ 0 :=
        fun k ↦ sub_nonpos.2 (hg_mem (φ k)).2.2
      exact sub_nonpos.1 (hw_nonpos _ _ hweak2 hmem)
    have hg₀_pert : g₀ ∈ P.pertSet p := ⟨hg₀_clamped, hg₀_le1, hg₀_le2⟩
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ P.primalObj (g (φ k))) :=
      IsCoboundedUnder.of_frequently_le (a := r) (Frequently.of_forall fun k ↦ hgr (φ k))
    have hlsc : P.primalObj g₀ ≤ liminf (fun k ↦ P.primalObj (g (φ k))) atTop :=
      P.convexOn_primalObj.le_liminf_of_tendsto_toWeakSpace isClosed_univ
        (P.continuous_primalObj.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ g₀)
        (fun k ↦ mem_univ (g (φ k))) hlim hcobdd
    have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ P.primalObj (g (φ k))) := by
      refine Filter.isBoundedUnder_of ⟨-B, fun k ↦ ?_⟩
      have h0 := hbd (g (φ k)) (hg_mem (φ k)).1
      rw [← P.primalObj_eq_clampedQuadratic] at h0
      have hsq : 0 ≤ A * ‖g (φ k)‖ ^ 2 := mul_nonneg hA.le (sq_nonneg _)
      linarith
    have hlim_le : liminf (fun k ↦ P.primalObj (g (φ k))) atTop ≤ r :=
      Filter.liminf_le_of_frequently_le (Frequently.of_forall fun k ↦ hgr (φ k)) hbdd_below
    have hinf_le : P.pertValue p ≤ (P.primalObj g₀ : EReal) := sInf_le ⟨g₀, hg₀_pert, rfl⟩
    exact hinf_le.trans (EReal.coe_le_coe_iff.2 (hlsc.trans hlim_le))

private lemma fenchelConjugate_pertValue_mem {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-z) =
      -((P.dualFun z : ℝ) : EReal) := by
  classical
  rw [mem_nonnegCone_iff] at hz
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (DualSpace a b)) fun p ↦ ?_
    by_cases hne : (P.pertSet p).Nonempty
    · obtain ⟨gp, hgp, -, hvp⟩ := P.exists_min_pertSet hne
      rw [hvp, innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      have h1 : ⟪h2ValL a b gp - P.f, (WithLp.ofLp z).1⟫ ≤
          ⟪(WithLp.ofLp p).1, (WithLp.ofLp z).1⟫ :=
        inner_le_inner_of_nonneg hgp.2.1 hz.1
      have h2 : ⟪-(h2ValL a b gp), (WithLp.ofLp z).2⟫ ≤
          ⟪(WithLp.ofLp p).2, (WithLp.ofLp z).2⟫ :=
        inner_le_inner_of_nonneg hgp.2.2 hz.2
      have hinner : ⟪p, -z⟫ =
          -(⟪(WithLp.ofLp p).1, (WithLp.ofLp z).1⟫ + ⟪(WithLp.ofLp p).2, (WithLp.ofLp z).2⟫) := by
        rw [WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, inner_neg_right]
        ring
      have hlag_p : -P.lagrangian gp z ≤ -P.dualFun z :=
        neg_le_neg (P.dualFun_le_lagrangian z hgp.1)
      have hlag_eq : -P.lagrangian gp z =
          -(⟪h2ValL a b gp - P.f, (WithLp.ofLp z).1⟫ +
            ⟪-(h2ValL a b gp), (WithLp.ofLp z).2⟫) - P.primalObj gp := by
        dsimp only [lagrangian]
        have hc1 : ⟪(WithLp.ofLp z).1, h2ValL a b gp - P.f⟫ =
            ⟪h2ValL a b gp - P.f, (WithLp.ofLp z).1⟫ := real_inner_comm _ _
        have hc2 : ⟪(WithLp.ofLp z).2, h2ValL a b gp⟫ =
            ⟪h2ValL a b gp, (WithLp.ofLp z).2⟫ := real_inner_comm _ _
        rw [hc1, hc2, inner_neg_left]
        ring
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      have htop : P.pertValue p = ⊤ := by simp [pertValue, hne]
      rw [htop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  · set gz := P.dualSubproblemSol z
    set pz : DualSpace a b := WithLp.toLp 2 (h2ValL a b gz - P.f, -(h2ValL a b gz))
    have hgz_pert : gz ∈ P.pertSet pz :=
      ⟨P.clampedQuadraticMin_mem_clampedSet (P.dualTilt z), by simp [pz], by simp [pz]⟩
    have hle_pv : P.pertValue pz ≤ (P.primalObj gz : EReal) := sInf_le ⟨gz, hgz_pert, rfl⟩
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue pz (-z)
    have hpz1 : (WithLp.ofLp pz).1 = h2ValL a b gz - P.f := rfl
    have hpz2 : (WithLp.ofLp pz).2 = -(h2ValL a b gz) := rfl
    have heq : ⟪pz, -z⟫ - P.primalObj gz = -P.dualFun z := by
      have hc1 : ⟪h2ValL a b gz - P.f, (WithLp.ofLp z).1⟫ =
          ⟪(WithLp.ofLp z).1, h2ValL a b gz - P.f⟫ := real_inner_comm _ _
      have hc2 : ⟪h2ValL a b gz, (WithLp.ofLp z).2⟫ =
          ⟪(WithLp.ofLp z).2, h2ValL a b gz⟫ := real_inner_comm _ _
      rw [WithLp.prod_inner_apply, hpz1, hpz2, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg,
        inner_neg_right, inner_neg_right, inner_neg_left, neg_neg, hc1, hc2]
      dsimp only [dualFun, lagrangian]
      change -(⟪(WithLp.ofLp z).1, h2ValL a b gz - P.f⟫) +
          ⟪(WithLp.ofLp z).2, h2ValL a b gz⟫ - P.primalObj gz =
        -(P.primalObj gz + ⟪(WithLp.ofLp z).1, h2ValL a b gz - P.f⟫ -
          ⟪(WithLp.ofLp z).2, h2ValL a b gz⟫)
      ring
    have h1 : -((P.dualFun z : ℝ) : EReal) ≤ (⟪pz, -z⟫ : EReal) - P.pertValue pz := by
      rw [← EReal.coe_neg, ← heq, EReal.coe_sub]
      exact EReal.sub_le_sub le_rfl hle_pv
    simpa only [innerₗ_apply_apply] using h1.trans hsub

private lemma fenchelConjugate_pertValue_notMem {z : DualSpace a b} (hz : z ∉ nonnegCone a b) :
    TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-z) = ⊤ := by
  set S := TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-z)
  have hge : ∀ t : ℝ, (t : EReal) ≤ S := by
    intro t
    let u : L2Interval a b := (-(WithLp.ofLp z).1) ⊔ 0
    let v : L2Interval a b := (-(WithLp.ofLp z).2) ⊔ 0
    have hu_nn : 0 ≤ u := le_sup_right
    have hv_nn : 0 ≤ v := le_sup_right
    have hnorm_pos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      by_contra hle
      have h0 : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 0 := not_lt.1 hle
      have hu0 : u = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]))
      have hv0 : v = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]))
      have hz1 : 0 ≤ (WithLp.ofLp z).1 := by
        have hle1 : -(WithLp.ofLp z).1 ≤ 0 := by rw [← hu0]; exact le_sup_left
        exact neg_nonpos.1 hle1
      have hz2 : 0 ≤ (WithLp.ofLp z).2 := by
        have hle2 : -(WithLp.ofLp z).2 ≤ 0 := by rw [← hv0]; exact le_sup_left
        exact neg_nonpos.1 hle2
      exact hz ⟨hz1, hz2⟩
    let c : ℝ := ‖u‖ ^ 2 + ‖v‖ ^ 2
    let r : ℝ := max 0 ((t + 1 + P.primalObj P.g0) / c)
    let pr : DualSpace a b := WithLp.toLp 2 (r • u, r • v)
    have hr_nn : 0 ≤ r := le_max_left _ _
    have hg0_pert : P.g0 ∈ P.pertSet pr := by
      refine ⟨P.g0_trace, ?_, ?_⟩
      · have hle0 : h2ValL a b P.g0 - P.f ≤ 0 := sub_nonpos.2 P.g0_le_f
        exact hle0.trans (by simpa [pr] using smul_nonneg_l2 hr_nn hu_nn)
      · have hle0 : -(h2ValL a b P.g0) ≤ 0 := neg_nonpos.2 P.g0_nonneg
        exact hle0.trans (by simpa [pr] using smul_nonneg_l2 hr_nn hv_nn)
    have hpv_le : P.pertValue pr ≤ (P.primalObj P.g0 : EReal) := sInf_le ⟨P.g0, hg0_pert, rfl⟩
    have hpr1 : (WithLp.ofLp pr).1 = r • u := rfl
    have hpr2 : (WithLp.ofLp pr).2 = r • v := rfl
    have hinner : ⟪pr, -z⟫ = r * c := by
      rw [WithLp.prod_inner_apply, hpr1, hpr2, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg,
        real_inner_smul_left, real_inner_smul_left]
      rw [inner_posPart_neg_eq_norm_sq, inner_posPart_neg_eq_norm_sq]
      dsimp only [c]
      ring
    have hlt : (t : EReal) < (⟪pr, -z⟫ : EReal) - P.pertValue pr := by
      have hrc : t + 1 ≤ r * c - P.primalObj P.g0 := by
        have h1 : (t + 1 + P.primalObj P.g0) / c ≤ r := le_max_right _ _
        have h2 := (div_le_iff₀ hnorm_pos).1 h1
        linarith
      have hcoe : (t : EReal) < ((r * c - P.primalObj P.g0 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (by linarith)
      refine hcoe.trans_le ?_
      rw [← hinner, EReal.coe_sub]
      exact EReal.sub_le_sub le_rfl hpv_le
    exact hlt.le.trans (by
      simpa only [innerₗ_apply_apply] using
        TauCeti.sub_le_fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue pr (-z))
  by_contra hntop
  have hnbot : S ≠ ⊥ := fun hbot ↦ by
    have h0 := hge 0
    rw [hbot] at h0
    exact not_le_of_gt (EReal.bot_lt_coe 0) h0
  have hbad := hge (S.toReal + 1)
  nth_rw 2 [← EReal.coe_toReal hntop hnbot] at hbad
  rw [EReal.coe_le_coe_iff] at hbad
  linarith

/-- **Unconditional strong duality (`Lemma 2`, `main.tex:247–249`, `ex_supplement.tex:129–176`)**:
zero duality gap `sSup (P.dualFun '' nonnegCone a b) = P.primalObj P.primalMinimizer`, proved via
the Hilbert Fenchel–Moreau theorem without requiring a strict interior Slater point. -/
theorem strongDuality_dualFun :
    BddAbove (P.dualFun '' nonnegCone a b) ∧
      sSup (P.dualFun '' nonnegCone a b) = P.primalObj P.primalMinimizer := by
  classical
  have hbdd : BddAbove (P.dualFun '' nonnegCone a b) :=
    ⟨P.primalObj P.primalMinimizer, by
      rintro _ ⟨z, hz, rfl⟩
      exact P.dualFun_le_primalMinimizer hz⟩
  have hne_im : (P.dualFun '' nonnegCone a b).Nonempty := ⟨_, ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩⟩
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    P.convex_epigraph_pertValue P.lowerSemicontinuous_pertValue P.pertValue_ne_bot
  have h0 := congrArg (fun f ↦ f (0 : DualSpace a b)) hfm
  rw [P.pertValue_zero] at h0
  have hdual_sup :
      ((sSup (P.dualFun '' nonnegCone a b) : ℝ) : EReal) =
        TauCeti.fenchelConjugate (innerₗ (DualSpace a b))
          (TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue) 0 := by
    rw [TauCeti.fenchelConjugate_apply]
    simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
    have hbi : (⨆ w : DualSpace a b,
          -(TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue w)) =
        ⨆ z : DualSpace a b,
          -(TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-z)) := by
      refine le_antisymm (iSup_le fun w ↦ le_iSup_of_le (-w) (by simp))
        (iSup_le fun z ↦ le_iSup (fun w : DualSpace a b ↦
          -(TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue w)) (-z))
    rw [hbi]
    set S : EReal := ⨆ z : DualSpace a b,
      -(TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-z))
    have hS_le : S ≤ ((sSup (P.dualFun '' nonnegCone a b) : ℝ) : EReal) := by
      refine iSup_le fun z ↦ ?_
      by_cases hz : z ∈ nonnegCone a b
      · rw [P.fenchelConjugate_pertValue_mem hz, neg_neg, EReal.coe_le_coe_iff]
        exact le_csSup hbdd ⟨z, hz, rfl⟩
      · rw [P.fenchelConjugate_pertValue_notMem hz, EReal.neg_top]
        exact bot_le
    have hS_ge0 : ((P.dualFun 0 : ℝ) : EReal) ≤ S := by
      have hz0 : (0 : DualSpace a b) ∈ nonnegCone a b := ⟨le_rfl, le_rfl⟩
      refine le_trans ?_ (le_iSup (fun z : DualSpace a b ↦
        -(TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-z))) 0)
      rw [P.fenchelConjugate_pertValue_mem hz0, neg_neg]
    have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hS_ge0
      exact not_le_of_gt (EReal.bot_lt_coe (P.dualFun 0)) hS_ge0
    have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
      rw [htop] at hS_le
      exact not_le_of_gt (EReal.coe_lt_top _) hS_le
    refine le_antisymm ?_ hS_le
    rw [← EReal.coe_toReal hS_ne_top hS_ne_bot, EReal.coe_le_coe_iff]
    refine csSup_le hne_im ?_
    rintro _ ⟨z, hz, rfl⟩
    have hle_S : ((P.dualFun z : ℝ) : EReal) ≤ S := by
      refine le_trans ?_ (le_iSup (fun w : DualSpace a b ↦
        -(TauCeti.fenchelConjugate (innerₗ (DualSpace a b)) P.pertValue (-w))) z)
      rw [P.fenchelConjugate_pertValue_mem hz, neg_neg]
    rw [← EReal.coe_toReal hS_ne_top hS_ne_bot, EReal.coe_le_coe_iff] at hle_S
    exact hle_S
  rw [← hdual_sup, EReal.coe_eq_coe_iff] at h0
  exact ⟨hbdd, h0⟩

end StrongDuality

end VariationalBaseline

end Papers.arxiv_2601_01343
