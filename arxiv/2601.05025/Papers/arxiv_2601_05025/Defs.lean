module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.BidualMultiplier
public import PaperLib.Analysis.Semigroups.ExponentialDichotomy
public import PaperLib.Analysis.Semigroups.Spectral
public import PaperLib.Analysis.UnboundedOperator.BanachAdjoint
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Semigroups.Group.ComplexLinear

import PaperLib.Analysis.Semigroups.DatkoPazy
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Section 1: Basic Notations, Positive Operators, Positive Semigroups, and Spectral / Growth Bounds

This module formalizes Section 1 ("Introduction: What is the question?" and "Terminology",
`ams-sec1.tex:7-72`) and the shared carrier interfaces for `arXiv:2601.05025` by Ulrich Groh:

* Positive operators (`IsPositiveOperator`), positive dual functionals (`IsPositiveFunctional`),
  dual adjoint operators (`dualAdjoint`), peripheral spectrum (`peripheralSpectrum`), and resolvent
  pole orders (`IsPoleOfOrder`) via `MeromorphicAt` and `meromorphicOrderAt`.
* Positive $C_0$-semigroups (`IsPositiveSemigroup`) and strongly continuous groups of positive
  operators (`IsPositiveGroup`) on ordered complex Banach spaces and $C^*$-algebras.
* Section 1 spectral bound $\mathrm{s}(A)$ (`TauCeti.Semigroups.complexSpectralBound`) and growth
  bound $\omega_0$ (`StronglyContinuousSemigroup.growthBound`) relations (`ams-sec1.tex:26-64`),
  including the spectral radius identity $r(T(t)) = \mathrm{e}^{\omega_0 t}$ for $t > 0$
  (`gelfandRadius_complexLinearOperator_eq_exp_of_growthBound_eq`,
  `spectralRadius_complexLinearOperator_toReal_eq_exp_of_growthBound_eq`).
* Positive-cone complex Jordan decomposition into at most four positive elements
  (`ams-sec3.tex:48-73`), additivity of the dual norm on the positive cone of $\mathfrak{A}^*$
  (`ams-sec3.tex:193`), and the positive-cone Uniform Boundedness Principle
  (`ams-sec2.tex:69,90`, `ams-sec3.tex:254`).
* Unified ordered complex Banach space and $W^*$-algebra predual structure
  (`IsJordanOrderedSpace`, `WStarPredual`) covering both $C^*$-algebras $\mathfrak{A}$ and
  preduals $\mathfrak{A}_*$ of $W^*$-algebras $\mathfrak{A}$ (`ams-sec3.tex:13-15,336-383`),
  including the Sherman–Takeda bidual predual realization for $\mathfrak{A}^*$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2601_05025

/-! ### Positive operators, dual positive functionals, dual adjoints, and pole orders -/

section PositiveOperatorsDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous $\mathbb{C}$-linear operator $T \in \mathcal{L}(E)$ on an ordered complex normed
space $E$ is **positive** (`ams-sec2.tex:16`) if $0 \le x$ implies $0 \le T x$ for all $x \in E$. -/
@[expose] def IsPositiveOperator [PartialOrder E] (T : E →L[ℂ] E) : Prop :=
  ∀ x : E, 0 ≤ x → 0 ≤ T x

theorem isPositiveOperator_def [PartialOrder E] (T : E →L[ℂ] E) :
    IsPositiveOperator T = ∀ x : E, 0 ≤ x → 0 ≤ T x := by
  rfl

theorem isPositiveOperator_iff [PartialOrder E] {T : E →L[ℂ] E} :
    IsPositiveOperator T ↔ ∀ x : E, 0 ≤ x → 0 ≤ T x := by
  rfl

theorem IsPositiveOperator.apply_nonneg [PartialOrder E] {T : E →L[ℂ] E}
    (hT : IsPositiveOperator T) {x : E} (hx : 0 ≤ x) : 0 ≤ T x :=
  hT x hx

theorem IsPositiveOperator.id [PartialOrder E] :
    IsPositiveOperator (ContinuousLinearMap.id ℂ E) :=
  fun _ hx ↦ hx

theorem IsPositiveOperator.one [PartialOrder E] :
    IsPositiveOperator (1 : E →L[ℂ] E) :=
  fun _ hx ↦ hx

theorem IsPositiveOperator.comp [PartialOrder E] {S T : E →L[ℂ] E}
    (hS : IsPositiveOperator S) (hT : IsPositiveOperator T) :
    IsPositiveOperator (S.comp T) :=
  fun _ hx ↦ hS _ (hT _ hx)

theorem IsPositiveOperator.mul [PartialOrder E] {S T : E →L[ℂ] E}
    (hS : IsPositiveOperator S) (hT : IsPositiveOperator T) :
    IsPositiveOperator (S * T) :=
  hS.comp hT

theorem IsPositiveOperator.pow [PartialOrder E] {T : E →L[ℂ] E}
    (hT : IsPositiveOperator T) (n : ℕ) :
    IsPositiveOperator (T ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact IsPositiveOperator.one
  | succ n ih =>
    rw [pow_succ']
    exact hT.mul ih

/-- A continuous linear functional $\phi \in E^*$ is **positive** (`0 ≤ φ`, `ams-sec2.tex:18`) if
$0 \le \phi(x)$ in $\mathbb{C}$ (i.e. $\mathrm{Re}\,\phi(x) \ge 0$ and
$\mathrm{Im}\,\phi(x) = 0$) for every $0 \le x \in E$. -/
@[expose] def IsPositiveFunctional [PartialOrder E] (φ : StrongDual ℂ E) : Prop :=
  ∀ x : E, 0 ≤ x → 0 ≤ φ x

theorem isPositiveFunctional_def [PartialOrder E] (φ : StrongDual ℂ E) :
    IsPositiveFunctional φ = ∀ x : E, 0 ≤ x → 0 ≤ φ x := by
  rfl

theorem isPositiveFunctional_iff [PartialOrder E] {φ : StrongDual ℂ E} :
    IsPositiveFunctional φ ↔ ∀ x : E, 0 ≤ x → 0 ≤ φ x := by
  rfl

theorem IsPositiveFunctional.apply_nonneg [PartialOrder E] {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) : 0 ≤ φ x :=
  hφ x hx

theorem IsPositiveFunctional.re_nonneg [PartialOrder E] {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) : 0 ≤ (φ x).re :=
  (Complex.nonneg_iff.mp (hφ x hx)).1

theorem IsPositiveFunctional.im_eq_zero [PartialOrder E] {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) : (φ x).im = 0 :=
  (Complex.nonneg_iff.mp (hφ x hx)).2.symm

theorem IsPositiveFunctional.ofReal_re_eq [PartialOrder E] {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) : ((φ x).re : ℂ) = φ x := by
  conv_rhs => rw [← Complex.re_add_im (φ x), hφ.im_eq_zero hx]
  simp

theorem IsPositiveFunctional.norm_apply_eq_re [PartialOrder E] {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) : ‖φ x‖ = (φ x).re := by
  conv_lhs => rw [← hφ.ofReal_re_eq hx]
  rw [Complex.norm_real, Real.norm_of_nonneg (hφ.re_nonneg hx)]

theorem IsPositiveFunctional.zero [PartialOrder E] :
    IsPositiveFunctional (0 : StrongDual ℂ E) :=
  fun _ _ ↦ le_rfl

theorem IsPositiveFunctional.add [PartialOrder E] {φ ψ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) (hψ : IsPositiveFunctional ψ) :
    IsPositiveFunctional (φ + ψ) :=
  fun x hx ↦ add_nonneg (hφ x hx) (hψ x hx)

theorem IsPositiveFunctional.real_smul [PartialOrder E] {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveFunctional (c • φ) := by
  intro x hx
  change 0 ≤ c • φ x
  rw [Complex.real_smul]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (hφ x hx)

/-- The Banach-space adjoint operator $T' : E^* \to E^*$ of $T \in \mathcal{L}(E)$
(`ams-sec2.tex:53`), acting by $(T'\phi)(x) = \phi(T x)$. -/
@[expose] def dualAdjoint (T : E →L[ℂ] E) : StrongDual ℂ E →L[ℂ] StrongDual ℂ E :=
  ContinuousLinearMap.precomp ℂ T

theorem dualAdjoint_def (T : E →L[ℂ] E) :
    dualAdjoint T = ContinuousLinearMap.precomp ℂ T := by
  rfl

@[simp]
theorem dualAdjoint_apply (T : E →L[ℂ] E) (φ : StrongDual ℂ E) :
    dualAdjoint T φ = φ.comp T := by
  rfl

theorem dualAdjoint_apply_apply (T : E →L[ℂ] E) (φ : StrongDual ℂ E) (x : E) :
    dualAdjoint T φ x = φ (T x) := by
  rfl

theorem IsPositiveOperator.isPositiveFunctional_dualAdjoint [PartialOrder E]
    {T : E →L[ℂ] E} (hT : IsPositiveOperator T) {φ : StrongDual ℂ E}
    (hφ : IsPositiveFunctional φ) :
    IsPositiveFunctional (dualAdjoint T φ) :=
  fun _ hx ↦ hφ _ (hT _ hx)

/-- The Banach dual adjoint $A' : D(A') \subseteq E^* \to E^*$ of a densely defined unbounded
$\mathbb{C}$-linear operator $A : D(A) \subseteq E \to E$, where $\phi \in D(A')$ iff there exists
(a unique) $\psi \in E^*$ such that $\phi(A x) = \psi(x)$ for all $x \in D(A)$. -/
@[expose] def unboundedDualAdjoint (A : E →ₗ.[ℂ] E) (hdense : Dense (A.domain : Set E)) :
    StrongDual ℂ E →ₗ.[ℂ] StrongDual ℂ E :=
  PaperLib.LinearPMap.dualAdjoint A hdense

theorem mem_unboundedDualAdjoint_domain_iff (A : E →ₗ.[ℂ] E)
    (hdense : Dense (A.domain : Set E)) (φ : StrongDual ℂ E) :
    φ ∈ (unboundedDualAdjoint A hdense).domain ↔
      ∃ ψ : StrongDual ℂ E, ∀ x : A.domain, φ (A x) = ψ (x : E) :=
  PaperLib.LinearPMap.mem_dualAdjoint_domain_iff A hdense φ

theorem unboundedDualAdjoint_apply_eq {A : E →ₗ.[ℂ] E} (hdense : Dense (A.domain : Set E))
    (φ : (unboundedDualAdjoint A hdense).domain) {ψ : StrongDual ℂ E}
    (hψ : ∀ x : A.domain, (φ : StrongDual ℂ E) (A x) = ψ (x : E)) :
    unboundedDualAdjoint A hdense φ = ψ :=
  PaperLib.LinearPMap.dualAdjoint_apply_eq hdense φ hψ

theorem unboundedDualAdjoint_apply {A : E →ₗ.[ℂ] E} (hdense : Dense (A.domain : Set E))
    (φ : (unboundedDualAdjoint A hdense).domain) (x : A.domain) :
    (unboundedDualAdjoint A hdense φ) (x : E) = (φ : StrongDual ℂ E) (A x) :=
  PaperLib.LinearPMap.dualAdjoint_apply hdense φ x

/-- The peripheral spectrum $\{\alpha \in \sigma(T) \colon |\alpha| = r(T)\}$ of a bounded linear
operator $T \in \mathcal{L}(E)$ (`ams-sec2.tex:136`). -/
@[expose] def peripheralSpectrum (T : E →L[ℂ] E) : Set ℂ :=
  {α ∈ spectrum ℂ T | ‖α‖ = (spectralRadius ℂ T).toReal}

theorem peripheralSpectrum_def (T : E →L[ℂ] E) :
    peripheralSpectrum T = {α ∈ spectrum ℂ T | ‖α‖ = (spectralRadius ℂ T).toReal} := by
  rfl

theorem mem_peripheralSpectrum_iff {T : E →L[ℂ] E} {α : ℂ} :
    α ∈ peripheralSpectrum T ↔ α ∈ spectrum ℂ T ∧ ‖α‖ = (spectralRadius ℂ T).toReal := by
  rfl

/-- A point $\alpha \in \mathbb{C}$ is a **pole of order $k$** ($k \ge 1$) of an operator-valued
function $R : \mathbb{C} \to \mathcal{L}(E)$ (`ams-sec2.tex:135`, `ams-sec3.tex:296`) if $R$ is
meromorphic at $\alpha$ with meromorphic order $-k$. -/
@[expose] def IsPoleOfOrder (R : ℂ → E →L[ℂ] E) (α : ℂ) (k : ℕ) : Prop :=
  1 ≤ k ∧ MeromorphicAt R α ∧ meromorphicOrderAt R α = ((-k : ℤ) : WithTop ℤ)

theorem isPoleOfOrder_def (R : ℂ → E →L[ℂ] E) (α : ℂ) (k : ℕ) :
    IsPoleOfOrder R α k =
      (1 ≤ k ∧ MeromorphicAt R α ∧ meromorphicOrderAt R α = ((-k : ℤ) : WithTop ℤ)) := by
  rfl

theorem isPoleOfOrder_iff {R : ℂ → E →L[ℂ] E} {α : ℂ} {k : ℕ} :
    IsPoleOfOrder R α k ↔
      1 ≤ k ∧ MeromorphicAt R α ∧ meromorphicOrderAt R α = ((-k : ℤ) : WithTop ℤ) := by
  rfl

/-- If $\alpha$ is a pole of order $k$ of $R$, then for every $m > k$,
$(z - \alpha)^m R(z) \to 0$ as $z \to \alpha$ ($z \neq \alpha$). -/
theorem IsPoleOfOrder.tendsto_pow_smul_zero_of_gt {R : ℂ → E →L[ℂ] E} {α : ℂ} {k m : ℕ}
    (hpole : IsPoleOfOrder R α k) (hkm : k < m) :
    Tendsto (fun z : ℂ ↦ (z - α) ^ m • R z) (𝓝[≠] α) (𝓝 0) := by
  obtain ⟨-, hmero, hord⟩ := hpole
  obtain ⟨g, hg_an, -, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hord
  have hcongr : (fun z : ℂ ↦ (z - α) ^ m • R z) =ᶠ[𝓝[≠] α]
      fun z : ℂ ↦ (z - α) ^ (m - k) • g z := by
    filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hzne
    have hsub : z - α ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz, smul_smul, ← zpow_natCast (z - α) m, ← zpow_add₀ hsub]
    have hexp : (m : ℤ) + -(k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  refine Tendsto.congr' hcongr.symm ?_
  have hzero : (α - α) ^ (m - k) • g α = 0 := by
    rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hkm), zero_smul]
  rw [← hzero]
  exact (((continuousAt_id.sub continuousAt_const).pow (m - k)).smul
    hg_an.continuousAt).tendsto.mono_left nhdsWithin_le_nhds

/-- If $\alpha$ is a pole of order $k$ of $R$ and $(z_n)$ is a sequence in
$\mathbb{C} \setminus \{\alpha\}$ converging to $\alpha$ along which
$\|(z_n - \alpha)^m R(z_n)\| \to 0$, then $k < m$. -/
theorem IsPoleOfOrder.lt_of_tendsto_norm_pow_smul_zero {R : ℂ → E →L[ℂ] E} {α : ℂ} {k m : ℕ}
    (hpole : IsPoleOfOrder R α k) {z : ℕ → ℂ}
    (hz_tend : Tendsto z atTop (𝓝[≠] α))
    (hlim : Tendsto (fun n : ℕ ↦ ‖(z n - α) ^ m • R (z n)‖) atTop (𝓝 0)) :
    k < m := by
  by_contra! hle
  obtain ⟨-, hmero, hord⟩ := hpole
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hord
  have hz_nhds : Tendsto z atTop (𝓝 α) := tendsto_nhds_of_tendsto_nhdsWithin hz_tend
  have hgn_tend : Tendsto (fun n : ℕ ↦ ‖g (z n)‖) atTop (𝓝 ‖g α‖) :=
    (hg_an.continuousAt.tendsto.comp hz_nhds).norm
  have hgn_zero : Tendsto (fun n : ℕ ↦ ‖g (z n)‖) atTop (𝓝 0) := by
    have hev : ∀ᶠ n : ℕ in atTop, ‖g (z n)‖ ≤ ‖(z n - α) ^ m • R (z n)‖ := by
      have hball : ∀ᶠ w : ℂ in 𝓝[≠] α, ‖w - α‖ ≤ 1 := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [Metric.ball_mem_nhds α zero_lt_one] with w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        exact hw.le
      filter_upwards [hz_tend.eventually (hg_eq.and (hball.and self_mem_nhdsWithin))] with n hn
      rcases hn with ⟨hRz, hnorm_le, hzne⟩
      have hsub : z n - α ≠ 0 := sub_ne_zero.mpr hzne
      have hReq : (z n - α) ^ k • R (z n) = g (z n) := by
        rw [hRz, smul_smul, ← zpow_natCast (z n - α) k, ← zpow_add₀ hsub, add_neg_cancel,
          zpow_zero, one_smul]
      have hsplit : g (z n) = (z n - α) ^ (k - m) • ((z n - α) ^ m • R (z n)) := by
        rw [← hReq, smul_smul, ← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit, norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm_le)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hlim
  have hga0 : ‖g α‖ = 0 := tendsto_nhds_unique hgn_tend hgn_zero
  exact hg_ne (norm_eq_zero.mp hga0)

end PositiveOperatorsDefs

/-! ### Positive $C_0$-semigroups and positive $C_0$-groups -/

section PositiveSemigroupsDefs

open TauCeti.Semigroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A strongly continuous semigroup $(T(t))_{t \ge 0}$ on an ordered complex normed space $E$ is a
**positive $C_0$-semigroup** (`ams-sec1.tex:10`, `ams-sec3.tex:14,142`) if each operator $T(t)$
($t \ge 0$) is positive. -/
@[expose] def IsPositiveSemigroup [PartialOrder E] (S : StronglyContinuousSemigroup E) : Prop :=
  ∀ (t : ℝ≥0) (x : E), 0 ≤ x → 0 ≤ S t x

theorem isPositiveSemigroup_def [PartialOrder E] (S : StronglyContinuousSemigroup E) :
    IsPositiveSemigroup S = ∀ (t : ℝ≥0) (x : E), 0 ≤ x → 0 ≤ S t x := by
  rfl

theorem isPositiveSemigroup_iff [PartialOrder E] {S : StronglyContinuousSemigroup E} :
    IsPositiveSemigroup S ↔ ∀ (t : ℝ≥0) (x : E), 0 ≤ x → 0 ≤ S t x := by
  rfl

theorem IsPositiveSemigroup.apply_nonneg [PartialOrder E] {S : StronglyContinuousSemigroup E}
    (hS : IsPositiveSemigroup S) (t : ℝ≥0) {x : E} (hx : 0 ≤ x) : 0 ≤ S t x :=
  hS t x hx

theorem IsPositiveSemigroup.realOperator_nonneg [PartialOrder E]
    {S : StronglyContinuousSemigroup E} (hS : IsPositiveSemigroup S) (t : ℝ) {x : E} (hx : 0 ≤ x) :
    0 ≤ S.realOperator t x := by
  rw [S.realOperator_def]
  exact hS t.toNNReal x hx

theorem IsPositiveSemigroup.isPositiveOperator_complexLinearOperator [PartialOrder E]
    {S : StronglyContinuousSemigroup E} (hpos : IsPositiveSemigroup S)
    (hS : S.IsComplexLinear) (t : ℝ≥0) :
    IsPositiveOperator (S.complexLinearOperator hS t) := by
  intro x hx
  rw [S.complexLinearOperator_apply]
  exact hpos t x hx

/-- Exponentially shifting a positive $C_0$-semigroup by a real scalar $\omega$ preserves
positivity whenever nonnegative real scalar multiplication preserves the positive cone
(`ams-sec3.tex:162,232`). -/
theorem IsPositiveSemigroup.expShift [PartialOrder E]
    {S : StronglyContinuousSemigroup E} (hpos : IsPositiveSemigroup S)
    (hsmul : ∀ (c : ℝ) (x : E), 0 ≤ c → 0 ≤ x → 0 ≤ c • x) (ω : ℝ) :
    IsPositiveSemigroup (S.expShift ω) := by
  intro t x hx
  rw [StronglyContinuousSemigroup.expShift_apply_apply]
  exact hsmul _ _ (Real.exp_nonneg _) (hpos t x hx)

/-- A strongly continuous group $(U(t))_{t \in \mathbb{R}}$ on an ordered complex normed space $E$
is a **strongly continuous group of positive operators** (`ams-sec3.tex:314`) if $U(t)$ is positive
for every $t \in \mathbb{R}$. -/
@[expose] def IsPositiveGroup [PartialOrder E] (U : StronglyContinuousGroup E) : Prop :=
  ∀ (t : ℝ) (x : E), 0 ≤ x → 0 ≤ U t x

theorem isPositiveGroup_def [PartialOrder E] (U : StronglyContinuousGroup E) :
    IsPositiveGroup U = ∀ (t : ℝ) (x : E), 0 ≤ x → 0 ≤ U t x := by
  rfl

theorem isPositiveGroup_iff [PartialOrder E] {U : StronglyContinuousGroup E} :
    IsPositiveGroup U ↔ ∀ (t : ℝ) (x : E), 0 ≤ x → 0 ≤ U t x := by
  rfl

theorem IsPositiveGroup.toSemigroup [PartialOrder E] {U : StronglyContinuousGroup E}
    (hU : IsPositiveGroup U) :
    IsPositiveSemigroup U.toSemigroup := by
  intro t x hx
  rw [StronglyContinuousGroup.toSemigroup_apply]
  exact hU (t : ℝ) x hx

theorem IsPositiveGroup.reflect [PartialOrder E] {U : StronglyContinuousGroup E}
    (hU : IsPositiveGroup U) :
    IsPositiveGroup U.reflect := by
  intro t x hx
  rw [StronglyContinuousGroup.reflect_apply]
  exact hU (-t) x hx

end PositiveSemigroupsDefs

/-! ### Section 1: Spectral bound $\mathrm{s}(A)$, growth bound $\omega_0$, and
$r(T(t)) = \mathrm{e}^{\omega_0 t}$ -/

section Section1SpectralGrowth

open TauCeti.Semigroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Upper bound $r(T(t)) \le \mathrm{e}^{\omega t}$ for any valid growth exponent $\omega$ of $S$
(`ams-sec1.tex:46`). -/
theorem gelfandRadius_complexLinearOperator_le_exp_of_hasGrowthBound
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (t : ℝ≥0) :
    gelfandRadius (S.complexLinearOperator hS t) ≤ Real.exp (ω * (t : ℝ)) := by
  refine gelfandRadius_le_of_bound (C := M) (Real.exp_nonneg _) fun n ↦ ?_
  rw [S.complexLinearOperator_pow hS t n, S.norm_complexLinearOperator hS,
    ← S.realOperator_coe ((n : ℝ≥0) * t)]
  push_cast
  calc ‖S.realOperator ((n : ℝ) * (t : ℝ))‖
      ≤ M * Real.exp (ω * ((n : ℝ) * (t : ℝ))) :=
        hb.bound _ (mul_nonneg (Nat.cast_nonneg n) t.coe_nonneg)
    _ = M * (Real.exp (ω * (t : ℝ))) ^ n := by
        rw [← Real.exp_nat_mul]
        ring_nf

variable [CompleteSpace E]

/-- Section 1 (`ams-sec1.tex:38,61`): for any complex-linear $C_0$-semigroup $S$ on a complex
Banach space $E$ with generator $A = S.\text{complexGenerator } hS$, the spectral bound and growth
bound satisfy $-\infty \le \mathrm{s}(A) \le \omega_0 < \infty$. -/
theorem section1_spectralBound_le_growthBound_lt_top
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear) :
    ⊥ ≤ complexSpectralBound (S.complexGenerator hS) ∧
      complexSpectralBound (S.complexGenerator hS) ≤ S.growthBound ∧
      S.growthBound < ⊤ :=
  ⟨bot_le, S.complexSpectralBound_complexGenerator_le_growthBound hS, S.growthBound_lt_top⟩

/-- If $r(T(t)) < \mathrm{e}^{\omega t}$ at some $t > 0$, then the growth bound satisfies
$\omega_0(S) < \omega$ (`ams-sec1.tex:46`). -/
theorem growthBound_lt_of_gelfandRadius_complexLinearOperator_lt_exp
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear)
    {t : ℝ≥0} (ht : 0 < t) {ω : ℝ}
    (hlt : gelfandRadius (S.complexLinearOperator hS t) < Real.exp (ω * (t : ℝ))) :
    S.growthBound < (ω : EReal) := by
  set B := S.complexLinearOperator hS t
  set r : ℝ := (gelfandRadius B + Real.exp (ω * (t : ℝ))) / 2
  have hr_gt : gelfandRadius B < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (gelfandRadius_nonneg B).trans_lt hr_gt
  have hr_lt : r < Real.exp (ω * (t : ℝ)) := by dsimp only [r]; linarith
  obtain ⟨C, -, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hr_gt
  set q : ℝ := r / Real.exp (ω * (t : ℝ))
  have hq_nonneg : 0 ≤ q := div_nonneg hr_pos.le (Real.exp_nonneg _)
  have hq_lt_one : q < 1 := (div_lt_one (Real.exp_pos _)).mpr hr_lt
  have htend : Tendsto (fun n : ℕ ↦ C * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  set n₀ : ℕ := max N 1
  have hn₀_pos : 0 < (n₀ : ℝ≥0) * t :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right N 1)) ht
  have hnorm_shift : ‖(S.expShift ω) ((n₀ : ℝ≥0) * t)‖ < 1 := by
    rw [StronglyContinuousSemigroup.expShift_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _),
      ← S.norm_complexLinearOperator hS ((n₀ : ℝ≥0) * t),
      ← S.complexLinearOperator_pow hS t n₀]
    have hcoe : (((n₀ : ℝ≥0) * t : ℝ≥0) : ℝ) = (n₀ : ℝ) * (t : ℝ) := by push_cast; rfl
    rw [hcoe]
    have hle1 : Real.exp (-(ω * ((n₀ : ℝ) * (t : ℝ)))) * ‖B ^ n₀‖ ≤
        Real.exp (-(ω * ((n₀ : ℝ) * (t : ℝ)))) * (C * r ^ n₀) :=
      mul_le_mul_of_nonneg_left (hpow n₀) (Real.exp_nonneg _)
    have heq_q : Real.exp (-(ω * ((n₀ : ℝ) * (t : ℝ)))) * (C * r ^ n₀) = C * q ^ n₀ := by
      have hq_pow : q ^ n₀ = r ^ n₀ / (Real.exp (ω * (t : ℝ))) ^ n₀ := div_pow r _ n₀
      rw [hq_pow, ← Real.exp_nat_mul, Real.exp_neg]
      have hexp_eq : ω * ((n₀ : ℝ) * (t : ℝ)) = (n₀ : ℝ) * (ω * (t : ℝ)) := by ring
      rw [hexp_eq]
      ring
    exact (hle1.trans_eq heq_q).trans_lt (hN n₀ (le_max_left N 1))
  have hstab : (S.expShift ω).IsUniformlyExponentiallyStable :=
    (S.expShift ω).isUniformlyExponentiallyStable_of_exists_norm_lt_one
      ⟨(n₀ : ℝ≥0) * t, hn₀_pos, hnorm_shift⟩
  have hgb_lt : (S.expShift ω).growthBound < 0 :=
    ((S.expShift ω).isUniformlyExponentiallyStable_iff_growthBound_lt_zero).mp hstab
  rw [S.growthBound_expShift ω] at hgb_lt
  exact ((EReal.sub_lt_iff (.inl (EReal.coe_ne_bot ω))
    (.inl (EReal.coe_ne_top ω))).mp hgb_lt).trans_eq (zero_add (ω : EReal))

/-- Section 1 (`ams-sec1.tex:46`): when the growth bound of $S$ is a finite real number $\omega_0$
(`S.growthBound = (ω₀ : EReal)`), the spectral radius $r(T(t))$ satisfies
$r(T(t)) = \mathrm{e}^{\omega_0 t}$ for all $t > 0$. -/
theorem gelfandRadius_complexLinearOperator_eq_exp_of_growthBound_eq
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear)
    {ω₀ : ℝ} (hω₀ : S.growthBound = (ω₀ : EReal)) {t : ℝ≥0} (ht : 0 < t) :
    gelfandRadius (S.complexLinearOperator hS t) = Real.exp (ω₀ * (t : ℝ)) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun ω : ℝ ↦ Real.exp (ω * (t : ℝ))) ω₀ :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    have hlt_gb : S.growthBound < ((ω₀ + δ / 2 : ℝ) : EReal) := by
      rw [hω₀, EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hlt_gb
    have hle := gelfandRadius_complexLinearOperator_le_exp_of_hasGrowthBound S hS hb t
    have hdist : dist (ω₀ + δ / 2) ω₀ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hexp_dist := hδ hdist
    rw [Real.dist_eq] at hexp_dist
    have habs : Real.exp ((ω₀ + δ / 2) * (t : ℝ)) - Real.exp (ω₀ * (t : ℝ)) ≤
        |Real.exp ((ω₀ + δ / 2) * (t : ℝ)) - Real.exp (ω₀ * (t : ℝ))| := le_abs_self _
    linarith
  · by_contra! hlt
    have hgb_lt := growthBound_lt_of_gelfandRadius_complexLinearOperator_lt_exp S hS ht hlt
    exact hgb_lt.ne hω₀

/-- Section 1 (`ams-sec1.tex:46`): in terms of `spectralRadius ℂ`, when
`S.growthBound = (ω₀ : EReal)`,
`(spectralRadius ℂ (S.complexLinearOperator hS t)).toReal = Real.exp (ω₀ * (t : ℝ))` for all
$t > 0$. -/
theorem spectralRadius_complexLinearOperator_toReal_eq_exp_of_growthBound_eq
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear)
    {ω₀ : ℝ} (hω₀ : S.growthBound = (ω₀ : EReal)) {t : ℝ≥0} (ht : 0 < t) :
    (spectralRadius ℂ (S.complexLinearOperator hS t)).toReal = Real.exp (ω₀ * (t : ℝ)) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
    gelfandRadius_complexLinearOperator_eq_exp_of_growthBound_eq S hS hω₀ ht]

/-- When `S.growthBound = ⊥` ($\omega_0 = -\infty$), $r(T(t)) = 0$ for all $t > 0$. -/
theorem spectralRadius_complexLinearOperator_toReal_eq_zero_of_growthBound_eq_bot
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear)
    (hbot : S.growthBound = ⊥) {t : ℝ≥0} (ht : 0 < t) :
    (spectralRadius ℂ (S.complexLinearOperator hS t)).toReal = 0 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  suffices h0 : gelfandRadius (S.complexLinearOperator hS t) = 0 by simp [h0]
  refine le_antisymm ?_ (gelfandRadius_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have ht_real : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  set ω : ℝ := Real.log ε / (t : ℝ)
  have hlt : S.growthBound < (ω : EReal) := by rw [hbot]; exact EReal.bot_lt_coe ω
  obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hlt
  have hle := gelfandRadius_complexLinearOperator_le_exp_of_hasGrowthBound S hS hb t
  have hexp : ω * (t : ℝ) = Real.log ε := div_mul_cancel₀ _ ht_real.ne'
  rw [hexp, Real.exp_log hε] at hle
  exact hle

/-- Section 1 (`ams-sec1.tex:52-56`): for any complex-linear $C_0$-semigroup $S$ on a complex
Banach space $E$ with generator $A = S.\text{complexGenerator } hS$ and any $\lambda \in \mathbb{C}$
with $\mathrm{Re}(\lambda) > \omega_0$, $\lambda$ belongs to the resolvent set of $A$ and
$\mathcal{R}(\lambda, A) x = \int_0^\infty \mathrm{e}^{-\lambda s} T(s) x \, \mathrm{d}s$. -/
theorem section1_resolvent_eq_integral_of_growthBound_lt
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear)
    {lam : ℂ} (hlam : S.growthBound < (lam.re : EReal)) (x : E) :
    lam ∈ LinearPMap.resolventSet (S.complexGenerator hS) ∧
      LinearPMap.resolvent (S.complexGenerator hS) lam x =
        ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(lam * s)) • S.realOperator s x := by
  have hmid : ∃ ω : ℝ, S.growthBound < (ω : EReal) ∧ ω < lam.re := by
    rcases eq_or_ne S.growthBound ⊥ with hbot | hne_bot
    · exact ⟨lam.re - 1, hbot ▸ EReal.bot_lt_coe _, sub_one_lt _⟩
    · set g : ℝ := S.growthBound.toReal
      have hg : (g : EReal) = S.growthBound := EReal.coe_toReal S.growthBound_lt_top.ne hne_bot
      have hglt : g < lam.re := EReal.coe_lt_coe_iff.mp (hg.symm ▸ hlam)
      refine ⟨(g + lam.re) / 2, ?_, by linarith⟩
      rw [← hg, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨ω, hω_gt, hω_lt⟩ := hmid
  obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hω_gt
  exact ⟨S.mem_resolventSet_complexGenerator hS hb hω_lt,
    S.resolvent_complexGenerator_apply hS hb hω_lt x⟩

end Section1SpectralGrowth

/-! ### Four-positive-element Complex Jordan Decomposition & Uniform Boundedness Principle -/

section OrderedComplexBanach

/-- Unified predicate capturing the closed positive cone and four-positive-element complex Jordan
decomposition properties of both a $C^*$-algebra $\mathfrak{A}$ and the predual $\mathfrak{A}_*$ of
a $W^*$-algebra $\mathfrak{A}$ (`ams-sec3.tex:11-15,48-73,97`). -/
structure IsJordanOrderedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [PartialOrder E] : Prop where
  /-- The positive cone $\{x \in E \colon 0 \le x\}$ is closed in the norm topology of $E$. -/
  isClosed_nonneg : IsClosed {x : E | 0 ≤ x}
  /-- The positive cone of $E$ is closed under addition. -/
  add_nonneg : ∀ {x y : E}, 0 ≤ x → 0 ≤ y → 0 ≤ x + y
  /-- The positive cone of $E$ is closed under nonnegative real scalar multiplication. -/
  smul_nonneg : ∀ {c : ℝ} {x : E}, 0 ≤ c → 0 ≤ x → 0 ≤ c • x
  /-- There exists $m \ge 0$ such that every $x \in E$ decomposes as
  $x = \sum_{j=0}^3 \mathrm{i}^j x_j$ with $0 \le x_j \in E$ and $\|x_j\| \le m \|x\|$
  (`ams-sec3.tex:57-64,97`). -/
  exists_bound_sum_four_nonneg : ∃ m : ℝ, 0 ≤ m ∧ ∀ x : E,
    ∃ x_j : Fin 4 → E, (∀ j, 0 ≤ x_j j) ∧ (∀ j, ‖x_j j‖ ≤ m * ‖x‖) ∧
      x = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • x_j j
  /-- Every $x' \in E^*$ decomposes as $x' = \sum_{j=0}^3 \mathrm{i}^j x'_j$ with
  $0 \le x'_j \in E^*$ and $\|x'_j\| \le \|x'\|$ (`ams-sec3.tex:48,57-64,97`). -/
  exists_sum_four_dual_nonneg : ∀ φ : StrongDual ℂ E,
    ∃ φ_j : Fin 4 → StrongDual ℂ E,
      (∀ j, IsPositiveFunctional (φ_j j)) ∧ (∀ j, ‖φ_j j‖ ≤ ‖φ‖) ∧
        φ = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • φ_j j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]

theorem IsJordanOrderedSpace.exists_sum_four_nonneg (hE : IsJordanOrderedSpace E) (x : E) :
    ∃ x_j : Fin 4 → E, (∀ j, 0 ≤ x_j j) ∧
      x = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • x_j j := by
  obtain ⟨_, _, hm⟩ := hE.exists_bound_sum_four_nonneg
  obtain ⟨x_j, hx_pos, _, hx_eq⟩ := hm x
  exact ⟨x_j, hx_pos, hx_eq⟩

theorem IsJordanOrderedSpace.finset_sum_nonneg (hE : IsJordanOrderedSpace E)
    {ι : Type*} (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hE.add_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Given `hE : IsJordanOrderedSpace E`, the norm of any vector $x \in E$ is bounded by $4$
times the supremum of $|\phi(x)|$ over positive dual contractions $0 \le \phi \in E^*$
($\|\phi\| \le 1$). -/
theorem IsJordanOrderedSpace.norm_le_four_mul_of_forall_dual_nonneg
    (hE : IsJordanOrderedSpace E) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ φ : StrongDual ℂ E, IsPositiveFunctional φ → ‖φ‖ ≤ 1 → ‖φ x‖ ≤ C) :
    ‖x‖ ≤ 4 * C := by
  have hsingle : ∀ φ : StrongDual ℂ E, IsPositiveFunctional φ → ‖φ x‖ ≤ C * ‖φ‖ := by
    intro φ hφ
    rcases eq_or_lt_of_le (norm_nonneg φ) with hφ0 | hφ_pos
    · have h0 : φ = 0 := norm_eq_zero.mp hφ0.symm
      simp [h0]
    · set φ₁ : StrongDual ℂ E := ‖φ‖⁻¹ • φ
      have hφ₁_pos : IsPositiveFunctional φ₁ := hφ.real_smul (inv_nonneg.mpr hφ_pos.le)
      have hφ₁_norm : ‖φ₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le), inv_mul_cancel₀ hφ_pos.ne']
      have hb := hbound φ₁ hφ₁_pos hφ₁_norm
      have heq : φ₁ x = (‖φ‖⁻¹ : ℝ) • φ x := rfl
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le)] at hb
      linarith [(inv_mul_le_iff₀ hφ_pos).mp hb]
  refine NormedSpace.norm_le_dual_bound ℂ x (by positivity) fun φ ↦ ?_
  obtain ⟨ψ, hψ_pos, hψ_norm, hφ_eq⟩ := hE.exists_sum_four_dual_nonneg φ
  have happly : φ x = ∑ i : Fin 4, Complex.I ^ (i : ℕ) * ψ i x := by
    conv_lhs => rw [hφ_eq]
    simp [sum_apply, smul_apply, smul_eq_mul]
  change ‖φ x‖ ≤ 4 * C * ‖φ‖
  rw [happly]
  calc ‖∑ i : Fin 4, Complex.I ^ (i : ℕ) * ψ i x‖
      ≤ ∑ i : Fin 4, ‖Complex.I ^ (i : ℕ) * ψ i x‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖ψ i x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    _ ≤ ∑ _i : Fin 4, C * ‖φ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (hsingle (ψ i) (hψ_pos i)).trans (mul_le_mul_of_nonneg_left (hψ_norm i) hC)
    _ = 4 * C * ‖φ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-- Given `hE : IsJordanOrderedSpace E` and a contractive four-positive decomposition on $E$,
the operator norm of any $R \in \mathcal{L}(E)$ is controlled by $16$ times the supremum of
$|\phi(R x)|$ over positive contractions $0 \le \phi \in E^*$ ($\|\phi\| \le 1$) and $0 \le x \in E$
($\|x\| \le 1$). -/
theorem IsJordanOrderedSpace.opNorm_le_sixteen_mul_of_forall_nonneg
    (hE : IsJordanOrderedSpace E)
    (hunit : ∀ x : E, ∃ x_j : Fin 4 → E, (∀ j, 0 ≤ x_j j) ∧ (∀ j, ‖x_j j‖ ≤ ‖x‖) ∧
      x = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • x_j j)
    (R : E →L[ℂ] E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (φ : StrongDual ℂ E) (x : E),
      IsPositiveFunctional φ → ‖φ‖ ≤ 1 → 0 ≤ x → ‖x‖ ≤ 1 → ‖φ (R x)‖ ≤ C) :
    ‖R‖ ≤ 16 * C := by
  have hvec : ∀ y : E, 0 ≤ y → ‖R y‖ ≤ 4 * C * ‖y‖ := by
    intro y hy
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
    · have h0 : y = 0 := norm_eq_zero.mp hy0.symm
      simp [h0]
    · set y₁ : E := ‖y‖⁻¹ • y
      have hy₁_pos : 0 ≤ y₁ := hE.smul_nonneg (inv_nonneg.mpr hy_pos.le) hy
      have hy₁_norm : ‖y₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hRy₁ : ‖R y₁‖ ≤ 4 * C :=
        hE.norm_le_four_mul_of_forall_dual_nonneg (R y₁) hC fun φ hφ hφ_norm ↦
          hbound φ y₁ hφ hφ_norm hy₁_pos hy₁_norm
      have heq : R y₁ = (‖y‖⁻¹ : ℝ) • R y := R.map_smul_of_tower ‖y‖⁻¹ y
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hRy₁
      linarith [(inv_mul_le_iff₀ hy_pos).mp hRy₁]
  refine R.opNorm_le_bound (by positivity) fun x ↦ ?_
  obtain ⟨y, hy_pos, hy_norm, hx_eq⟩ := hunit x
  have hRx : R x = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • R (y j) := by
    conv_lhs => rw [hx_eq]
    simp [map_sum, map_smul]
  rw [hRx]
  calc ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) • R (y j)‖
      ≤ ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) • R (y j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin 4, ‖R (y j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    _ ≤ ∑ _j : Fin 4, 4 * C * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (hvec (y j) (hy_pos j)).trans
          (mul_le_mul_of_nonneg_left (hy_norm j) (by positivity))
    _ = 16 * C * ‖x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-- **Positive-Cone Uniform Boundedness Principle (two-sided form)** (`ams-sec2.tex:69`,
`ams-sec3.tex:254`): if a family of operators $(R_i)_{i \in \iota}$ in $\mathcal{L}(E)$ on a
complete space $E$ has unbounded operator norms, then there exist $0 \le \phi \in E^*$ with
$\|\phi\| \le 1$ and $0 \le x \in E$ with $\|x\| \le 1$ such that $i \mapsto |\phi(R_i x)|$ is
unbounded. -/
theorem IsJordanOrderedSpace.exists_nonneg_unbounded_of_norm_unbounded
    [CompleteSpace E] (hE : IsJordanOrderedSpace E) {ι : Type*} (R : ι → E →L[ℂ] E)
    (hunb : ∀ C : ℝ, ∃ i : ι, C < ‖R i‖) :
    ∃ (φ : StrongDual ℂ E) (x : E),
      IsPositiveFunctional φ ∧ ‖φ‖ ≤ 1 ∧ 0 ≤ x ∧ ‖x‖ ≤ 1 ∧
        ∀ M : ℝ, ∃ i : ι, M < ‖φ (R i x)‖ := by
  by_contra! hbdd
  have hvec_bdd : ∀ y : E, 0 ≤ y → ‖y‖ ≤ 1 → ∃ C : ℝ, ∀ i : ι, ‖R i y‖ ≤ C := by
    intro y hy hy_norm
    have hdual_pt : ∀ φ : StrongDual ℂ E, ∃ M : ℝ,
        ∀ i : ι, ‖(NormedSpace.inclusionInDoubleDual ℂ E (R i y)) φ‖ ≤ M := by
      intro φ
      obtain ⟨ψ, hψ_pos, hψ_norm, hφ_eq⟩ := hE.exists_sum_four_dual_nonneg φ
      have hcomp : ∀ j : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, ‖ψ j (R i y)‖ ≤ M := by
        intro j
        rcases eq_or_lt_of_le (norm_nonneg (ψ j)) with h0 | hpos
        · have hψ0 : ψ j = 0 := norm_eq_zero.mp h0.symm
          exact ⟨0, le_rfl, fun i ↦ by simp [hψ0]⟩
        · set ψ₁ : StrongDual ℂ E := ‖ψ j‖⁻¹ • ψ j
          have hψ₁_pos : IsPositiveFunctional ψ₁ := (hψ_pos j).real_smul (inv_nonneg.mpr hpos.le)
          have hψ₁_norm : ‖ψ₁‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
          obtain ⟨M₀, hM₀⟩ := hbdd ψ₁ y hψ₁_pos hψ₁_norm hy hy_norm
          refine ⟨max M₀ 0 * ‖ψ j‖, by positivity, fun i ↦ ?_⟩
          have hi := (hM₀ i).trans (le_max_left M₀ 0)
          have heq : ψ₁ (R i y) = (‖ψ j‖⁻¹ : ℝ) • ψ j (R i y) := rfl
          rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hi
          linarith [(inv_mul_le_iff₀ hpos).mp hi]
      choose M hM_nn hM using hcomp
      refine ⟨∑ j : Fin 4, M j, fun i ↦ ?_⟩
      change ‖φ (R i y)‖ ≤ ∑ j : Fin 4, M j
      have happly : φ (R i y) = ∑ j : Fin 4, Complex.I ^ (j : ℕ) * ψ j (R i y) := by
        conv_lhs => rw [hφ_eq]
        simp [sum_apply, smul_apply, smul_eq_mul]
      rw [happly]
      calc ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) * ψ j (R i y)‖
          ≤ ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) * ψ j (R i y)‖ := norm_sum_le _ _
        _ = ∑ j : Fin 4, ‖ψ j (R i y)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        _ ≤ ∑ j : Fin 4, M j := Finset.sum_le_sum fun j _ ↦ hM j i
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i ↦ NormedSpace.inclusionInDoubleDual ℂ E (R i y))
      hdual_pt
    refine ⟨C, fun i ↦ ?_⟩
    refine (NormedSpace.norm_le_dual_bound ℂ (R i y) (norm_nonneg _) fun φ ↦ ?_).trans (hC i)
    simpa [mul_comm] using (NormedSpace.inclusionInDoubleDual ℂ E (R i y)).le_opNorm φ
  have hpointwise : ∀ x : E, ∃ C : ℝ, ∀ i : ι, ‖R i x‖ ≤ C := by
    intro x
    obtain ⟨y, hy_pos, hx_eq⟩ := hE.exists_sum_four_nonneg x
    have hcomp : ∀ j : Fin 4, ∃ C : ℝ, ∀ i : ι, ‖R i (y j)‖ ≤ C := by
      intro j
      rcases eq_or_lt_of_le (norm_nonneg (y j)) with h0 | hpos
      · have hy0 : y j = 0 := norm_eq_zero.mp h0.symm
        exact ⟨0, fun i ↦ by simp [hy0]⟩
      · set y₁ : E := ‖y j‖⁻¹ • y j
        have hy₁_pos : 0 ≤ y₁ := hE.smul_nonneg (inv_nonneg.mpr hpos.le) (hy_pos j)
        have hy₁_norm : ‖y₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
        obtain ⟨C₀, hC₀⟩ := hvec_bdd y₁ hy₁_pos hy₁_norm
        refine ⟨max C₀ 0 * ‖y j‖, fun i ↦ ?_⟩
        have hi := (hC₀ i).trans (le_max_left C₀ 0)
        have heq : R i y₁ = (‖y j‖⁻¹ : ℝ) • R i (y j) := (R i).map_smul_of_tower ‖y j‖⁻¹ (y j)
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hi
        linarith [(inv_mul_le_iff₀ hpos).mp hi]
    choose C hC using hcomp
    refine ⟨∑ j : Fin 4, C j, fun i ↦ ?_⟩
    have hRx : R i x = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • R i (y j) := by
      conv_lhs => rw [hx_eq]
      simp [map_sum, map_smul]
    rw [hRx]
    calc ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) • R i (y j)‖
        ≤ ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) • R i (y j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 4, ‖R i (y j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
      _ ≤ ∑ j : Fin 4, C j := Finset.sum_le_sum fun j _ ↦ hC j i
  obtain ⟨C', hC'⟩ := banach_steinhaus hpointwise
  obtain ⟨i, hi⟩ := hunb C'
  exact (hC' i).not_gt hi

/-- **Positive-Cone Uniform Boundedness Principle (dual adjoint form)** (`ams-sec2.tex:90-94`):
if a family of operators $(R_i)_{i \in \iota}$ in $\mathcal{L}(E)$ on a complete space $E$ has
unbounded operator norms, then there exists a positive functional $0 \le \phi \in E^*$ with
$\|\phi\| \le 1$ such that $i \mapsto \|R_i' \phi\|$ is unbounded. -/
theorem IsJordanOrderedSpace.exists_nonneg_dual_unbounded_of_norm_unbounded
    [CompleteSpace E] (hE : IsJordanOrderedSpace E) {ι : Type*} (R : ι → E →L[ℂ] E)
    (hunb : ∀ C : ℝ, ∃ i : ι, C < ‖R i‖) :
    ∃ φ : StrongDual ℂ E,
      IsPositiveFunctional φ ∧ ‖φ‖ ≤ 1 ∧
        ∀ M : ℝ, ∃ i : ι, M < ‖dualAdjoint (R i) φ‖ := by
  obtain ⟨φ, x, hφ_pos, hφ_norm, -, hx_norm, hunb_pt⟩ :=
    hE.exists_nonneg_unbounded_of_norm_unbounded R hunb
  refine ⟨φ, hφ_pos, hφ_norm, fun M ↦ ?_⟩
  obtain ⟨i, hi⟩ := hunb_pt (max M 0)
  refine ⟨i, (le_max_left M 0).trans_lt (hi.trans_le ?_)⟩
  calc ‖φ (R i x)‖
      = ‖dualAdjoint (R i) φ x‖ := rfl
    _ ≤ ‖dualAdjoint (R i) φ‖ * ‖x‖ := (dualAdjoint (R i) φ).le_opNorm x
    _ ≤ ‖dualAdjoint (R i) φ‖ * 1 :=
        mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
    _ = ‖dualAdjoint (R i) φ‖ := mul_one _

end OrderedComplexBanach

/-! ### $C^*$-algebra positive-cone Jordan decomposition and dual norm additivity -/

section CStarPositiveCone

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def starStrongDual {X : Type*} [NonUnitalSeminormedRing X] [StarRing X]
    [NormedStarGroup X] [NormedSpace ℂ X] [StarModule ℂ X] (f : StrongDual ℂ X) :
    StrongDual ℂ X :=
  LinearMap.mkContinuous
    { toFun x := star (f (star x))
      map_add' x y := by simp [star_add]
      map_smul' c x := by simp [star_smul] }
    ‖f‖ fun x ↦ by
      change ‖star (f (star x))‖ ≤ ‖f‖ * ‖x‖
      rw [norm_star]
      exact (f.le_opNorm (star x)).trans_eq (by rw [norm_star])

@[simp]
private lemma starStrongDual_apply {X : Type*} [NonUnitalSeminormedRing X] [StarRing X]
    [NormedStarGroup X] [NormedSpace ℂ X] [StarModule ℂ X] (f : StrongDual ℂ X) (x : X) :
    starStrongDual f x = star (f (star x)) := rfl

private lemma norm_starStrongDual_le {X : Type*} [NonUnitalSeminormedRing X] [StarRing X]
    [NormedStarGroup X] [NormedSpace ℂ X] [StarModule ℂ X] (f : StrongDual ℂ X) :
    ‖starStrongDual f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- Every continuous linear functional $\phi \in \mathfrak{A}^*$ on a (possibly non-unital)
$C^*$-algebra $\mathfrak{A}$ decomposes into four positive continuous linear functionals
$\phi = \sum_{j=0}^3 \mathrm{i}^j \phi_j$ with $0 \le \phi_j \in \mathfrak{A}^*$ and
$\|\phi_j\| \le \|\phi\|$ (`ams-sec3.tex:48,57-64,97,207`). -/
theorem cstar_exists_sum_four_dual_nonneg (φ : StrongDual ℂ A) :
    ∃ φ_j : Fin 4 → StrongDual ℂ A,
      (∀ j, IsPositiveFunctional (φ_j j)) ∧ (∀ j, ‖φ_j j‖ ≤ ‖φ‖) ∧
        φ = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • φ_j j := by
  let g₁ : StrongDual ℂ A := (2⁻¹ : ℂ) • (φ + starStrongDual φ)
  let g₂ : StrongDual ℂ A := (-(2⁻¹ : ℂ) * Complex.I) • (φ - starStrongDual φ)
  have hg₁_herm (a : A) : g₁ (star a) = star (g₁ a) := by
    change (2⁻¹ : ℂ) * (φ (star a) + star (φ (star (star a)))) =
      star ((2⁻¹ : ℂ) * (φ a + star (φ (star a))))
    rw [star_star]
    simp only [star_mul, star_add, star_star, star_inv₀, star_ofNat]
    ring
  have hg₂_herm (a : A) : g₂ (star a) = star (g₂ a) := by
    have hstarI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
    change (-(2⁻¹ : ℂ) * Complex.I) * (φ (star a) - star (φ (star (star a)))) =
      star ((-(2⁻¹ : ℂ) * Complex.I) * (φ a - star (φ (star a))))
    rw [star_star]
    simp only [star_mul, star_sub, star_star, star_neg, star_inv₀, star_ofNat, hstarI]
    ring
  have hg₁_norm : ‖g₁‖ ≤ ‖φ‖ := by
    calc ‖g₁‖ = ‖(2⁻¹ : ℂ)‖ * ‖φ + starStrongDual φ‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖starStrongDual φ‖) := by
          rw [(by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
          gcongr
          exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖φ‖) := by
          gcongr
          exact norm_starStrongDual_le φ
      _ = ‖φ‖ := by ring
  have hg₂_norm : ‖g₂‖ ≤ ‖φ‖ := by
    have hcoeff : ‖(-(2⁻¹ : ℂ) * Complex.I)‖ = (2 : ℝ)⁻¹ := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
      norm_num
    calc ‖g₂‖ = ‖(-(2⁻¹ : ℂ) * Complex.I)‖ * ‖φ - starStrongDual φ‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖starStrongDual φ‖) := by
          rw [hcoeff]
          gcongr
          exact norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖φ‖ + ‖φ‖) := by
          gcongr
          exact norm_starStrongDual_le φ
      _ = ‖φ‖ := by ring
  obtain ⟨ω₀, ω₂, hω_re, hω_re_norm⟩ :=
    CStarAlgebra.exists_positiveLinearMap_sub_of_isHermitian g₁ hg₁_herm
  obtain ⟨ω₁, ω₃, hω_im, hω_im_norm⟩ :=
    CStarAlgebra.exists_positiveLinearMap_sub_of_isHermitian g₂ hg₂_herm
  let ψ₀ : StrongDual ℂ A := (PositiveContinuousLinearMap.ofClass ω₀ : A →L[ℂ] ℂ)
  let ψ₁ : StrongDual ℂ A := (PositiveContinuousLinearMap.ofClass ω₁ : A →L[ℂ] ℂ)
  let ψ₂ : StrongDual ℂ A := (PositiveContinuousLinearMap.ofClass ω₂ : A →L[ℂ] ℂ)
  let ψ₃ : StrongDual ℂ A := (PositiveContinuousLinearMap.ofClass ω₃ : A →L[ℂ] ℂ)
  refine ⟨![ψ₀, ψ₁, ψ₂, ψ₃], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact fun a ha ↦ ω₀.map_nonneg ha
    · exact fun a ha ↦ ω₁.map_nonneg ha
    · exact fun a ha ↦ ω₂.map_nonneg ha
    · exact fun a ha ↦ ω₃.map_nonneg ha
  · intro j
    have h₀_nn : 0 ≤ ‖ψ₀‖ := norm_nonneg ψ₀
    have h₂_nn : 0 ≤ ‖ψ₂‖ := norm_nonneg ψ₂
    have h₁_nn : 0 ≤ ‖ψ₁‖ := norm_nonneg ψ₁
    have h₃_nn : 0 ≤ ‖ψ₃‖ := norm_nonneg ψ₃
    fin_cases j
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith
  · ext a
    simp only [Fin.sum_univ_four, Fin.coe_ofNat_eq_mod, Matrix.cons_val, Nat.reduceMod,
      pow_zero, pow_one, Complex.I_sq, Complex.I_pow_three]
    change φ a = (1 : ℂ) * ψ₀ a + Complex.I * ψ₁ a + (-1 : ℂ) * ψ₂ a + (-Complex.I) * ψ₃ a
    have h1 : ψ₀ a - ψ₂ a = g₁ a := (hω_re a).symm
    have h2 : ψ₁ a - ψ₃ a = g₂ a := (hω_im a).symm
    have hcomb : (1 : ℂ) * ψ₀ a + Complex.I * ψ₁ a + (-1 : ℂ) * ψ₂ a + (-Complex.I) * ψ₃ a =
        (ψ₀ a - ψ₂ a) + Complex.I * (ψ₁ a - ψ₃ a) := by ring
    rw [hcomb, h1, h2]
    change φ a = (2⁻¹ : ℂ) * (φ a + star (φ (star a))) +
      Complex.I * ((-(2⁻¹ : ℂ) * Complex.I) * (φ a - star (φ (star a))))
    have hcalc : (2⁻¹ : ℂ) * (φ a + star (φ (star a))) +
        Complex.I * ((-(2⁻¹ : ℂ) * Complex.I) * (φ a - star (φ (star a)))) =
        (2⁻¹ : ℂ) * (φ a + star (φ (star a))) -
        (2⁻¹ : ℂ) * (Complex.I * Complex.I) * (φ a - star (φ (star a))) := by ring
    rw [hcalc, Complex.I_mul_I]
    ring

/-- Every (possibly non-unital) $C^*$-algebra $\mathfrak{A}$ satisfies
`IsJordanOrderedSpace A` (`ams-sec3.tex:13-15`). -/
theorem cstarIsJordanOrderedSpace : IsJordanOrderedSpace A where
  isClosed_nonneg := isClosed_Ici
  add_nonneg hx hy := add_nonneg hx hy
  smul_nonneg hc hx := smul_nonneg hc hx
  exists_bound_sum_four_nonneg := ⟨1, zero_le_one, fun a ↦ by
    simpa only [one_mul] using CStarAlgebra.exists_sum_four_nonneg a⟩
  exists_sum_four_dual_nonneg := cstar_exists_sum_four_dual_nonneg

/-- Along any increasing approximate unit $l$ of a $C^*$-algebra $\mathfrak{A}$, every positive
functional $0 \le \phi \in \mathfrak{A}^*$ converges to $\|\phi\|$ (`ams-sec3.tex:193`). -/
theorem IsPositiveFunctional.tendsto_approximateUnit_opNorm
    {φ : StrongDual ℂ A} (hφ : IsPositiveFunctional φ)
    {l : Filter A} (hl : l.IsIncreasingApproximateUnit) :
    Tendsto φ l (𝓝 (‖φ‖ : ℂ)) := by
  let φP : A →P[ℂ] ℂ := PositiveContinuousLinearMap.mk₀ φ hφ
  exact φP.tendsto_nhds_opNorm hl

/-- **Additivity of the dual norm on the positive cone of $\mathfrak{A}^*$** (`ams-sec1.tex:15`,
`ams-sec3.tex:193`): for any $0 \le \phi, \psi \in \mathfrak{A}^*$,
$\|\phi + \psi\| = \|\phi\| + \|\psi\|$. -/
theorem IsPositiveFunctional.norm_add_eq
    {φ ψ : StrongDual ℂ A} (hφ : IsPositiveFunctional φ) (hψ : IsPositiveFunctional ψ) :
    ‖φ + ψ‖ = ‖φ‖ + ‖ψ‖ := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have : (CStarAlgebra.approximateUnit A).NeBot := hl.neBot
  have h1 : Tendsto (φ + ψ) (CStarAlgebra.approximateUnit A) (𝓝 (‖φ + ψ‖ : ℂ)) :=
    (hφ.add hψ).tendsto_approximateUnit_opNorm hl
  have h2 : Tendsto (φ + ψ) (CStarAlgebra.approximateUnit A) (𝓝 ((‖φ‖ + ‖ψ‖ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add]
    exact (hφ.tendsto_approximateUnit_opNorm hl).add (hψ.tendsto_approximateUnit_opNorm hl)
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique h1 h2)

/-- **Monotonicity of the dual norm on the positive cone of $\mathfrak{A}^*$**
(`ams-sec3.tex:190-201`): if $0 \le \phi \le \psi$ in $\mathfrak{A}^*$ (i.e. $0 \le \phi(a) \le
\psi(a)$ for all $0 \le a \in \mathfrak{A}$), then $\|\phi\| \le \|\psi\|$. -/
theorem IsPositiveFunctional.norm_le_of_le
    {φ ψ : StrongDual ℂ A} (hφ : IsPositiveFunctional φ)
    (hle : ∀ a : A, 0 ≤ a → φ a ≤ ψ a) :
    ‖φ‖ ≤ ‖ψ‖ := by
  have hdiff : IsPositiveFunctional (ψ - φ) := fun a ha ↦ sub_nonneg.mpr (hle a ha)
  have hψ : IsPositiveFunctional ψ := by
    have heq : ψ = φ + (ψ - φ) := (add_sub_cancel φ ψ).symm
    rw [heq]
    exact hφ.add hdiff
  have hsum : ‖ψ‖ = ‖φ‖ + ‖ψ - φ‖ := by
    conv_lhs => rw [show ψ = φ + (ψ - φ) from (add_sub_cancel φ ψ).symm]
    exact hφ.norm_add_eq hdiff
  linarith [norm_nonneg (ψ - φ)]

end CStarPositiveCone

/-! ### Predual of a $W^*$-algebra and bidual of a $C^*$-algebra -/

section WStarPredual

/-- A Banach space $E = \mathfrak{M}_*$ is a **predual of a $W^*$-algebra $\mathfrak{M}$**
(`ams-sec3.tex:14,334-340`, Sakai 1971) if $\mathfrak{M}$ is a unital $C^*$-algebra isometrically
isomorphic to $E^*$ via `toDualEquiv : M ≃ₗᵢ[ℂ] StrongDual ℂ E` in a manner compatible with the
positive cones ($0 \le \phi \iff \forall a \ge 0,\; 0 \le \langle \phi, a \rangle$).
By Sakai's theorem (`WStarPredual.toIsJordanOrderedSpace`), `IsJordanOrderedSpace E` follows
automatically whenever $E$ is complete. -/
structure WStarPredual (M E : Type*) [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E] where
  /-- Linear isometric isomorphism $\mathfrak{M} \simeq_{\mathrm{li}} (E)^*$. -/
  toDualEquiv : M ≃ₗᵢ[ℂ] StrongDual ℂ E
  /-- Compatibility of the predual positive cone $E_+$ with the $W^*$-algebra positive cone
  $\mathfrak{M}_+$. -/
  nonneg_iff : ∀ φ : E, 0 ≤ φ ↔ ∀ a : M, 0 ≤ a → 0 ≤ toDualEquiv a φ

variable {M E : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]

/-- Evaluation of `toDualEquiv a` on $E_+$ defines a positive functional on $E$ for every
$0 \le a \in \mathfrak{M}$. -/
theorem WStarPredual.isPositiveFunctional_toDualEquiv
    (hW : WStarPredual M E) {a : M} (ha : 0 ≤ a) :
    IsPositiveFunctional (hW.toDualEquiv a) :=
  fun φ hφ ↦ (hW.nonneg_iff φ).mp hφ a ha

/-- In the predual $E = \mathfrak{M}_*$ of a $W^*$-algebra $\mathfrak{M}$, every positive element
$0 \le \phi \in E$ has norm given by evaluation against the unit $\mathbbm{1} \in \mathfrak{M}$:
$(\|\phi\| : \mathbb{C}) = \langle \phi, \mathbbm{1} \rangle$ (`ams-sec3.tex:334,364`). -/
theorem WStarPredual.ofReal_norm_eq_toDualEquiv_one
    (hW : WStarPredual M E) {φ : E} (hφ : 0 ≤ φ) :
    (‖φ‖ : ℂ) = hW.toDualEquiv 1 φ := by
  let evalφ : StrongDual ℂ M :=
    (NormedSpace.inclusionInDoubleDual ℂ E φ).comp
      hW.toDualEquiv.toLinearIsometry.toContinuousLinearMap
  have heval_apply (a : M) : evalφ a = hW.toDualEquiv a φ := rfl
  have heval_pos : ∀ a : M, 0 ≤ a → 0 ≤ evalφ a := (hW.nonneg_iff φ).mp hφ
  let evalφP : M →P[ℂ] ℂ := PositiveContinuousLinearMap.mk₀ evalφ heval_pos
  have h1 : (‖evalφ‖ : ℂ) = hW.toDualEquiv 1 φ :=
    PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one evalφP
  have hnorm_eq : ‖evalφ‖ = ‖φ‖ := by
    refine le_antisymm
      (evalφ.opNorm_le_bound (norm_nonneg φ) fun a ↦ by
        calc ‖hW.toDualEquiv a φ‖
            ≤ ‖hW.toDualEquiv a‖ * ‖φ‖ := (hW.toDualEquiv a).le_opNorm φ
          _ = ‖a‖ * ‖φ‖ := by rw [hW.toDualEquiv.norm_map]
          _ = ‖φ‖ * ‖a‖ := mul_comm _ _)
      (NormedSpace.norm_le_dual_bound ℂ φ (norm_nonneg evalφ) fun ψ ↦ by
        have hψ : ψ = hW.toDualEquiv (hW.toDualEquiv.symm ψ) :=
          (hW.toDualEquiv.apply_symm_apply ψ).symm
        calc ‖ψ φ‖
            = ‖evalφ (hW.toDualEquiv.symm ψ)‖ := by
              conv_lhs => rw [hψ]
              rfl
          _ ≤ ‖evalφ‖ * ‖hW.toDualEquiv.symm ψ‖ := evalφ.le_opNorm _
          _ = ‖evalφ‖ * ‖ψ‖ := by rw [hW.toDualEquiv.symm.norm_map])
  rwa [hnorm_eq] at h1

theorem WStarPredual.norm_eq_re_toDualEquiv_one
    (hW : WStarPredual M E) {φ : E} (hφ : 0 ≤ φ) :
    ‖φ‖ = (hW.toDualEquiv 1 φ).re := by
  have h := congrArg Complex.re (hW.ofReal_norm_eq_toDualEquiv_one hφ)
  simpa using h

end WStarPredual

section CStarBidualPredual

open scoped CStarAlgebra InnerProductSpace

/-- Canonical partial order on the strong dual $\mathfrak{A}^*$ of a $C^*$-algebra $\mathfrak{A}$,
where $\phi \le \psi$ iff $\phi(a) \le \psi(a)$ for all $0 \le a \in \mathfrak{A}$
(`ams-sec3.tex:189,343`). -/
@[expose, instance_reducible]
def cstarDualPartialOrder (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : PartialOrder (StrongDual ℂ A) where
  le φ ψ := ∀ a : A, 0 ≤ a → φ a ≤ ψ a
  le_refl φ _ _ := le_rfl
  le_trans φ ψ η h1 h2 a ha := (h1 a ha).trans (h2 a ha)
  le_antisymm φ ψ h1 h2 := by
    ext a
    obtain ⟨a_j, ha_pos, -, rfl⟩ := CStarAlgebra.exists_sum_four_nonneg a
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [le_antisymm (h1 (a_j j) (ha_pos j)) (h2 (a_j j) (ha_pos j))]

theorem cstarDualPartialOrder_nonneg_iff (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : StrongDual ℂ A) :
    (cstarDualPartialOrder A).le 0 φ ↔ IsPositiveFunctional φ := by
  change (∀ a : A, 0 ≤ a → 0 ≤ φ a) ↔ IsPositiveFunctional φ
  rfl

/-- Under any `PartialOrder (StrongDual ℂ A)` whose positive cone is `IsPositiveFunctional`,
a positive functional `φ` on `A` pairs nonnegatively with every positive operator in the
enveloping von Neumann algebra `CStarAlgebra.envelopingVonNeumann A`. -/
theorem envelopingDualExt_nonneg_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : StrongDual ℂ A) :
    IsPositiveFunctional φ ↔
      ∀ x : CStarAlgebra.envelopingVonNeumann A,
        0 ≤ x → 0 ≤ CStarAlgebra.shermanTakedaEquiv A x φ := by
  refine ⟨fun hφ x hx ↦ ?_, fun h a ha ↦ ?_⟩
  · let ωP : A →P[ℂ] ℂ := PositiveContinuousLinearMap.mk₀ φ hφ
    obtain ⟨ξ, hξ, -⟩ := CStarAlgebra.exists_vector_eq_positiveLinearMap ωP.toPositiveLinearMap
    have hξ_sum (a : A) :
        φ a = ∑ i : Fin 1, ⟪![ξ] i, ((CStarAlgebra.envelopingRep A) a) (![ξ] i)⟫_ℂ := by
      rw [Fin.sum_univ_one]
      exact hξ a
    have hext := CStarAlgebra.envelopingDualExt_eq_sum_of_forall_apply_eq
      (f := φ) (N := 1) (ξ := ![ξ]) (η := ![ξ]) hξ_sum x
    rw [CStarAlgebra.shermanTakedaEquiv_apply, hext, Fin.sum_univ_one]
    simp only [Matrix.cons_val_fin_one]
    rw [StarOrderedRing.nonneg_iff] at hx
    refine AddSubmonoid.closure_induction
      (motive := fun (y : CStarAlgebra.envelopingVonNeumann A) _ ↦
        0 ≤ ⟪ξ, (y : CStarAlgebra.EnvelopingHilbert A →L[ℂ]
          CStarAlgebra.EnvelopingHilbert A) ξ⟫_ℂ)
      ?_ (by simp) (fun u v _ _ hu hv ↦ by simp [inner_add_right, add_nonneg hu hv]) hx
    intro y hy
    rcases hy with ⟨s, rfl⟩
    change 0 ≤ ⟪ξ, ((star s : CStarAlgebra.envelopingVonNeumann A) :
      CStarAlgebra.EnvelopingHilbert A →L[ℂ] CStarAlgebra.EnvelopingHilbert A)
      ((s : CStarAlgebra.EnvelopingHilbert A →L[ℂ] CStarAlgebra.EnvelopingHilbert A) ξ)⟫_ℂ
    have hstar : ((star s : CStarAlgebra.envelopingVonNeumann A) :
        CStarAlgebra.EnvelopingHilbert A →L[ℂ] CStarAlgebra.EnvelopingHilbert A) =
        ContinuousLinearMap.adjoint
          (s : CStarAlgebra.EnvelopingHilbert A →L[ℂ] CStarAlgebra.EnvelopingHilbert A) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      rfl
    rw [hstar, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((‖(s : CStarAlgebra.EnvelopingHilbert A →L[ℂ]
      CStarAlgebra.EnvelopingHilbert A) ξ‖ : ℂ) ^ 2)
    rw [← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨by simp only [Complex.ofReal_re]; positivity, rfl⟩
  · have hmono : 0 ≤ CStarAlgebra.toEnveloping A a := by
      rw [StarOrderedRing.nonneg_iff] at ha
      refine AddSubmonoid.closure_induction
        (motive := fun (y : A) _ ↦ 0 ≤ CStarAlgebra.toEnveloping A y)
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_nonneg hu hv) ha
      intro y hy
      rcases hy with ⟨s, rfl⟩
      rw [map_mul, map_star]
      exact star_mul_self_nonneg _
    simpa using h (CStarAlgebra.toEnveloping A a) hmono

/-- Sherman–Takeda realization of the dual $\mathfrak{A}^*$ of any (possibly non-unital)
$C^*$-algebra $\mathfrak{A}$ as the predual of its enveloping von Neumann algebra
`CStarAlgebra.envelopingVonNeumann A` (`ams-sec3.tex:378-380`). -/
def cstarDualWStarPredual (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [PartialOrder (StrongDual ℂ A)]
    (hcone : ∀ φ : StrongDual ℂ A, 0 ≤ φ ↔ IsPositiveFunctional φ) :
    WStarPredual (CStarAlgebra.envelopingVonNeumann A) (StrongDual ℂ A) where
  toDualEquiv := CStarAlgebra.shermanTakedaEquiv A
  nonneg_iff φ := (hcone φ).trans (envelopingDualExt_nonneg_iff φ)

end CStarBidualPredual

end Papers.arxiv_2601_05025
