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

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2602_10926.PositivityPreservers
public import Papers.arxiv_2602_10926.WellDefinedSemigroups

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2602_10926.PositivityProperties
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Resolvent Characterization of Generators of $\mathcal{C}$-Preserving Semigroups

Formalization of Chapter 10, Section 10.1 (*Description via the Resolvent*) of Philipp J. di Dio,
*Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra
and back* (`arXiv:2602.10926v1`, lines 5186–5440), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».conePreserverSet`, `Papers.«arxiv-2602.10926».coneGeneratorSet`,
  `Papers.«arxiv-2602.10926».posPreserverSet`, `Papers.«arxiv-2602.10926».posGeneratorSet`,
  `Papers.«arxiv-2602.10926».kPosGeneratorSet`: sets $\mathfrak{D}_{\mathcal{C}}$,
  $\mathfrak{d}_{\mathcal{C}}$, $\mathfrak{D}_+$, $\mathfrak{d}_+$, and
  $\mathfrak{d}_{\mathrm{Pos}(K)}$ of preservers and semigroup generators (Definition 130).
* `Papers.«arxiv-2602.10926».mem_coneGeneratorSet_iff_resolvent`: resolvent characterization of
  $\mathfrak{d}_{\mathcal{C}}$ on any family of finite-dimensional invariant subspaces
  (Proposition 131).
* `Papers.«arxiv-2602.10926».smul_id_mem_posGeneratorSet`,
  `Papers.«arxiv-2602.10926».pderiv_mem_posGeneratorSet`,
  `Papers.«arxiv-2602.10926».neg_pderiv_mem_posGeneratorSet`,
  `Papers.«arxiv-2602.10926».pderiv_sq_mem_posGeneratorSet`,
  `Papers.«arxiv-2602.10926».eulerDeriv1`,
  `Papers.«arxiv-2602.10926».eulerDeriv1_mem_posGeneratorSet`,
  `Papers.«arxiv-2602.10926».neg_eulerDeriv1_mem_posGeneratorSet`: Examples (a)–(d)
  (Examples 132) and Remark 6.4 (a)–(c) on sharpness of $[0, \varepsilon_d)$.

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 10, §10.1, lines 5186–5440):
  - Definition 130 (lines 5207–5221): `conePreserverSet`, `coneGeneratorSet`,
    `posPreserverSet`, `posGeneratorSet`, `kPosGeneratorSet`.
  - Proposition 131 (lines 5232–5331): `mem_coneGeneratorSet_iff_resolvent`.
  - Examples 132 (a)–(d) (lines 5334–5403) and Remark 6.4 (a)–(c)
    (lines 5406–5440): scalar multiplication, first derivative, second derivative, and Euler
    operator resolvents and interval-sharpness results.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Filter Function MeasureTheory MvPolynomial Set Topology
open scoped ENNReal

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
private abbrev PolyEnd (n : ℕ) := Module.End ℝ (MvPolynomial (Fin n) ℝ)
private abbrev PolySub (n : ℕ) := Submodule ℝ (MvPolynomial (Fin n) ℝ)

/-! ### 1. Preserver and Generator Sets (Definition 130) -/

section Definitions

variable {n : ℕ}

/-- The set $\mathfrak{D}_{\mathcal{C}} := \{T \in \mathrm{End}_{\mathbb{R}}(\mathbb{R}[x]) \mid
T(\mathcal{C}) \subseteq \mathcal{C}\}$ of $\mathcal{C}$-preservers (Definition 130). -/
@[nolint defsWithUnderscore]
def conePreserverSet (C : Set (MvPolynomial (Fin n) ℝ)) :
    Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {T | ∀ p ∈ C, T p ∈ C}

/-- Definitional expansion of `conePreserverSet`. -/
theorem conePreserverSet_def (C : Set (MvPolynomial (Fin n) ℝ)) :
    conePreserverSet C =
      {T : Module.End ℝ (MvPolynomial (Fin n) ℝ) | ∀ p ∈ C, T p ∈ C} := by rfl

/-- Membership characterization for `conePreserverSet`. -/
@[simp, grind =]
theorem mem_conePreserverSet_iff {C : Set (MvPolynomial (Fin n) ℝ)}
    {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    T ∈ conePreserverSet C ↔ ∀ p ∈ C, T p ∈ C := by rfl

/-- The identity operator belongs to `conePreserverSet C` for every set `C`. -/
theorem one_mem_conePreserverSet (C : Set (MvPolynomial (Fin n) ℝ)) :
    (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ conePreserverSet C :=
  fun _ hp ↦ hp

/-- `conePreserverSet C` is closed under operator composition. -/
theorem mul_mem_conePreserverSet {C : Set (MvPolynomial (Fin n) ℝ)}
    {S T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hS : S ∈ conePreserverSet C) (hT : T ∈ conePreserverSet C) :
    S * T ∈ conePreserverSet C :=
  fun p hp ↦ hS (T p) (hT p hp)

/-- The set $\mathfrak{d}_{\mathcal{C}} := \{A \in \mathfrak{d} \mid \forall t \ge 0,\;
e^{tA} \in \mathfrak{D}_{\mathcal{C}}\}$ of generators of $\mathcal{C}$-preserving semigroups
(Definition 130). -/
@[nolint defsWithUnderscore]
def coneGeneratorSet (C : Set (MvPolynomial (Fin n) ℝ)) :
    Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {A | ∃ hA : A ∈ fdSet n, ∀ t : ℝ, 0 ≤ t → fdExp A hA t ∈ conePreserverSet C}

/-- Definitional expansion of `coneGeneratorSet`. -/
theorem coneGeneratorSet_def (C : Set (MvPolynomial (Fin n) ℝ)) :
    coneGeneratorSet C =
      {A : Module.End ℝ (MvPolynomial (Fin n) ℝ) |
        ∃ hA : A ∈ fdSet n, ∀ t : ℝ, 0 ≤ t → fdExp A hA t ∈ conePreserverSet C} := by rfl

/-- Membership characterization for `coneGeneratorSet`. -/
@[simp, grind =]
theorem mem_coneGeneratorSet_iff {C : Set (MvPolynomial (Fin n) ℝ)}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ coneGeneratorSet C ↔
      ∃ hA : A ∈ fdSet n, ∀ t : ℝ, 0 ≤ t → fdExp A hA t ∈ conePreserverSet C := by rfl

/-- Every generator in `coneGeneratorSet C` belongs to `fdSet n`. -/
theorem mem_fdSet_of_mem_coneGeneratorSet {C : Set (MvPolynomial (Fin n) ℝ)}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ coneGeneratorSet C) :
    A ∈ fdSet n :=
  hA.1

/-- For $A \in \mathfrak{d}_{\mathcal{C}}$ and $t \ge 0$, $e^{tA}$ preserves $\mathcal{C}$. -/
theorem fdExp_mem_conePreserverSet_of_mem_coneGeneratorSet {C : Set (MvPolynomial (Fin n) ℝ)}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ coneGeneratorSet C)
    {t : ℝ} (ht : 0 ≤ t) :
    fdExp A (mem_fdSet_of_mem_coneGeneratorSet hA) t ∈ conePreserverSet C :=
  hA.2 t ht

/-- The set $\mathfrak{D}_+ := \mathfrak{D}_{\mathrm{Pos}(\mathbb{R}^n)}$ of positivity
preservers (Definition 130). -/
@[nolint defsWithUnderscore]
def posPreserverSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  conePreserverSet (MvPolynomial.posCone (Set.univ : Set (Fin n → ℝ)))

/-- Definitional expansion of `posPreserverSet`. -/
theorem posPreserverSet_def (n : ℕ) :
    posPreserverSet n = conePreserverSet (MvPolynomial.posCone (Set.univ : Set (Fin n → ℝ))) := by
  rfl

/-- Membership in `posPreserverSet n` is equivalent to `IsPositivityPreserver`. -/
@[simp, grind =]
theorem mem_posPreserverSet_iff {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    T ∈ posPreserverSet n ↔ IsPositivityPreserver T := by rfl

/-- The set $\mathfrak{d}_+ := \mathfrak{d}_{\mathrm{Pos}(\mathbb{R}^n)}$ of generators of
$\mathbb{R}^n$-positivity preserving semigroups (Definition 130). -/
@[nolint defsWithUnderscore]
def posGeneratorSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  coneGeneratorSet (MvPolynomial.posCone (Set.univ : Set (Fin n → ℝ)))

/-- Definitional expansion of `posGeneratorSet`. -/
theorem posGeneratorSet_def (n : ℕ) :
    posGeneratorSet n = coneGeneratorSet (MvPolynomial.posCone (Set.univ : Set (Fin n → ℝ))) := by
  rfl

/-- Membership characterization for `posGeneratorSet`. -/
@[simp, grind =]
theorem mem_posGeneratorSet_iff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ posGeneratorSet n ↔
      ∃ hA : A ∈ fdSet n, ∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (fdExp A hA t) := by rfl

/-- The set $\mathfrak{d}_{\mathrm{Pos}(K)}$ of generators of $K$-positivity preserving semigroups
for a subset $K \subseteq \mathbb{R}^n$ (Definition 130). -/
@[nolint defsWithUnderscore]
def kPosGeneratorSet (K : Set (Fin n → ℝ)) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  coneGeneratorSet (MvPolynomial.posCone K)

/-- Definitional expansion of `kPosGeneratorSet`. -/
theorem kPosGeneratorSet_def (K : Set (Fin n → ℝ)) :
    kPosGeneratorSet K = coneGeneratorSet (MvPolynomial.posCone K) := by rfl

/-- Membership characterization for `kPosGeneratorSet`. -/
@[simp, grind =]
theorem mem_kPosGeneratorSet_iff {K : Set (Fin n → ℝ)}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ kPosGeneratorSet K ↔
      ∃ hA : A ∈ fdSet n, ∀ t : ℝ, 0 ≤ t → IsKPositivityPreserver K (fdExp A hA t) := by rfl

/-- For $K = \mathbb{R}^n$, `kPosGeneratorSet Set.univ` equals `posGeneratorSet n`. -/
@[simp, grind =]
theorem kPosGeneratorSet_univ (n : ℕ) :
    kPosGeneratorSet (Set.univ : Set (Fin n → ℝ)) = posGeneratorSet n := by rfl

end Definitions

/-! ### 2. Resolvent Characterization of $\mathfrak{d}_{\mathcal{C}}$ (Proposition 131) -/

section ResolventCharacterization

variable {n : ℕ}

private lemma continuous_subtype_comp_equiv_polyLF (W : PolySub n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : W ≃ₗ[ℝ] E) :
    @Continuous E (Poly n) inferInstance (polyLFTopology n ℝ)
      (W.subtype.comp e.symm.toLinearMap) := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have _ : IsStrictLFSpace ℝ (Poly n) := isStrictLFSpace_polyLF n ℝ
  have _ : IsTopologicalAddGroup (Poly n) := isTopologicalAddGroup_polyLF n ℝ
  have _ : ContinuousSMul ℝ (Poly n) := IsStrictLFSpace.continuousSMul (𝕜 := ℝ) (E := Poly n)
  exact LinearMap.continuous_of_finiteDimensional (W.subtype.comp e.symm.toLinearMap)

private lemma isClosed_preimage_equiv_of_isClosed_polyLF {C : Set (Poly n)}
    (hC : @IsClosed _ (polyLFTopology n ℝ) C) (W : PolySub n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : W ≃ₗ[ℝ] E) :
    IsClosed {x : E | ((e.symm x : W) : Poly n) ∈ C} := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  exact hC.preimage (continuous_subtype_comp_equiv_polyLF W e)

private lemma convex_preimage_equiv_of_convex {C : Set (Poly n)} (hC : Convex ℝ C)
    (W : PolySub n) {E : Type*} [AddCommGroup E] [Module ℝ E] (e : W ≃ₗ[ℝ] E) :
    Convex ℝ {x : E | ((e.symm x : W) : Poly n) ∈ C} :=
  hC.linear_preimage (W.subtype.comp e.symm.toLinearMap)

private lemma exp_smul_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (M : 𝔸) (h : ℝ) (k : ℕ) :
    (NormedSpace.exp (h • M)) ^ k = NormedSpace.exp (((k : ℝ) * h) • M) := by
  induction k with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute
      (((Commute.refl M).smul_left _).smul_right _), ← add_smul]
    congr 2; push_cast; ring

private lemma ringInverse_smul_of_isUnit {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    {a : ℝ} (ha : a ≠ 0) {x : 𝔸} (hx : IsUnit x) :
    Ring.inverse (a • x) = a⁻¹ • Ring.inverse x := by
  obtain ⟨u, rfl⟩ := hx
  let v : 𝔸ˣ :=
    { val := a • (u : 𝔸)
      inv := a⁻¹ • u.inv
      val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, u.val_inv]
      inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, u.inv_val] }
  rw [show a • (u : 𝔸) = (v : 𝔸) from rfl, Ring.inverse_unit, Ring.inverse_unit]
  rfl

private lemma tendsto_nat_inv_nhdsNE_zero :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN))

private lemma tendsto_nat_mul_one_sub_exp_neg (γ : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - Real.exp (-γ * (N : ℝ)⁻¹))) atTop (𝓝 γ) := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-γ * s)) γ 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-γ)).exp
    simpa using h2.const_sub 1
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp tendsto_nat_inv_nhdsNE_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  simp [smul_eq_mul]

private lemma tendsto_nat_smul_one_sub_exp_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : E →L[ℝ] E) (γ : ℝ) :
    let _ : NormedAlgebra ℚ (E →L[ℝ] E) := TauCeti.normedAlgebraRatOfReal
    Tendsto (fun N : ℕ ↦
      (N : ℝ) • (1 - Real.exp (-γ * (N : ℝ)⁻¹) • NormedSpace.exp ((N : ℝ)⁻¹ • M)))
      atTop (𝓝 (γ • (1 : E →L[ℝ] E) - M)) := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := TauCeti.normedAlgebraRatOfReal
  have hd_sc : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-γ)).exp
  have hd_op : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) M 0 := by
    simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) M 0
  have hd_prod : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s) • NormedSpace.exp (s • M))
      (M - γ • (1 : E →L[ℝ] E)) 0 := by
    have h := hd_sc.fun_smul hd_op
    simpa [NormedSpace.exp_zero, sub_eq_add_neg] using h
  have hd_f : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-γ * s) • NormedSpace.exp (s • M))
      (γ • (1 : E →L[ℝ] E) - M) 0 := by
    simpa [neg_sub] using hd_prod.const_sub (1 : E →L[ℝ] E)
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd_f).comp tendsto_nat_inv_nhdsNE_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  simp [NormedSpace.exp_zero]

private lemma resolvent_mem_of_semigroup_mem {m : ℕ}
    [NormedAlgebra ℚ ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ))] (M : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {K : Set (Fin m → ℝ)} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    (hsemi : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, NormedSpace.exp (t • M) x ∈ K)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_lt : lam < (‖M‖ + 1)⁻¹) :
    ∃ u : ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ))ˣ,
      (u : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = 1 - lam • M ∧
      ∀ x ∈ K, u.inv x ∈ K := by
  let E := Fin m → ℝ
  have hpos : 0 < ‖M‖ + 1 := by positivity
  have hlam_mul : lam * (‖M‖ + 1) < 1 := by
    have h := mul_lt_mul_of_pos_right hlam_lt hpos
    rwa [inv_mul_cancel₀ hpos.ne'] at h
  have hnorm_lt : ‖lam • M‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm_lt
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  let γ : ℝ := lam⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hlam0
  have hM_lt_γ : ‖M‖ < γ := by
    have h1 : ‖M‖ + 1 < γ := (lt_inv_comm₀ hlam0 hpos).mp hlam_lt
    linarith
  have hγ_unit : IsUnit (γ • (1 : E →L[ℝ] E) - M) := by
    have heq : γ • (1 : E →L[ℝ] E) - M = γ • (u : E →L[ℝ] E) := by
      rw [hu, smul_sub, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
    rw [heq]
    exact ⟨{ val := γ • (u : E →L[ℝ] E)
             inv := γ⁻¹ • u.inv
             val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ_pos.ne', one_smul, u.val_inv]
             inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hγ_pos.ne', one_smul,
               u.inv_val] }, rfl⟩
  have hinv_eq : γ • Ring.inverse (γ • (1 : E →L[ℝ] E) - M) = u.inv := by
    have heq : γ • (1 : E →L[ℝ] E) - M = γ • (u : E →L[ℝ] E) := by
      rw [hu, smul_sub, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
    rw [heq, ringInverse_smul_of_isUnit hγ_pos.ne' u.isUnit, smul_smul, mul_inv_cancel₀ hγ_pos.ne',
      one_smul, Ring.inverse_unit]
    rfl
  let R : ℕ → (E →L[ℝ] E) := fun N ↦
    Real.exp (-γ * (N : ℝ)⁻¹) • NormedSpace.exp ((N : ℝ)⁻¹ • M)
  have hRN_norm : ∀ N : ℕ, 1 ≤ N → ‖R N‖ < 1 := fun N hN ↦ by
    have hh_pos : (0 : ℝ) < (N : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    have hexp_le : ‖NormedSpace.exp ((N : ℝ)⁻¹ • M)‖ ≤ Real.exp ((N : ℝ)⁻¹ * ‖M‖) := by
      have h1 := TauCeti.norm_exp_le_exp_norm (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
        ((N : ℝ)⁻¹ • M)
      rwa [norm_smul, Real.norm_of_nonneg hh_pos.le] at h1
    have hRle : ‖R N‖ ≤ Real.exp ((‖M‖ - γ) * (N : ℝ)⁻¹) := by
      dsimp only [R]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-γ * (N : ℝ)⁻¹) * ‖NormedSpace.exp ((N : ℝ)⁻¹ • M)‖
          ≤ Real.exp (-γ * (N : ℝ)⁻¹) * Real.exp ((N : ℝ)⁻¹ * ‖M‖) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
        _ = Real.exp ((‖M‖ - γ) * (N : ℝ)⁻¹) := by rw [← Real.exp_add]; congr 1; ring
    exact hRle.trans_lt
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hM_lt_γ) hh_pos))
  let evalX : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hstep_mem : ∀ N : ℕ, 1 ≤ N →
      (1 - Real.exp (-γ * (N : ℝ)⁻¹)) • (Ring.inverse (1 - R N) x) ∈ K := fun N hN ↦ by
    have hh_pos : (0 : ℝ) < (N : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    let r : ℝ := Real.exp (-γ * (N : ℝ)⁻¹)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ_pos) hh_pos)
    have hsum_x : HasSum (fun k : ℕ ↦ (R N ^ k) x) (Ring.inverse (1 - R N) x) :=
      (hasSum_geom_series_inverse (R N) (hRN_norm N hN)).map
        evalX.toLinearMap.toAddMonoidHom evalX.continuous
    have hsc_tend : Tendsto (fun M_lim : ℕ ↦ (1 - r) / (1 - r ^ M_lim)) atTop (𝓝 (1 - r)) := by
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
      have hcont : ContinuousAt (fun t : ℝ ↦ (1 - r) / (1 - t)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      have h1 := hcont.tendsto.comp hpow0
      rw [sub_zero, div_one] at h1
      exact h1
    refine hK_closed.mem_of_tendsto (hsc_tend.smul hsum_x.tendsto_sum_nat) ?_
    filter_upwards [eventually_ge_atTop 1] with M_lim hM_lim
    have hrM_lt : r ^ M_lim < 1 := pow_lt_one₀ hr_pos.le hr_lt (Nat.one_le_iff_ne_zero.mp hM_lim)
    have hden_pos : 0 < 1 - r ^ M_lim := sub_pos.mpr hrM_lt
    have hnum_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hsum_eq : ((1 - r) / (1 - r ^ M_lim)) • ∑ k ∈ Finset.range M_lim, (R N ^ k) x =
        ∑ k ∈ Finset.range M_lim,
          (((1 - r) / (1 - r ^ M_lim)) * r ^ k) •
            NormedSpace.exp (((k : ℝ) * (N : ℝ)⁻¹) • M) x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [R, r]
      rw [smul_pow, exp_smul_pow M (N : ℝ)⁻¹ k, smul_apply, smul_smul]
    rw [hsum_eq]
    refine hK_conv.sum_mem (fun k _ ↦ mul_nonneg (div_nonneg hnum_pos.le hden_pos.le)
        (pow_nonneg hr_pos.le k)) ?_
      (fun k _ ↦ hsemi _ (mul_nonneg (Nat.cast_nonneg k) hh_pos.le) x hx)
    rw [← Finset.mul_sum, geom_sum_eq hr_lt.ne]
    have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
    have h1rM : 1 - r ^ M_lim ≠ 0 := hden_pos.ne'
    field_simp [hr_sub, h1rM]; ring
  obtain ⟨w, hw⟩ := hγ_unit
  have hinv_cont : ContinuousAt Ring.inverse (γ • (1 : E →L[ℝ] E) - M) :=
    hw ▸ NormedRing.inverse_continuousAt w
  have hop_tend : Tendsto (fun N : ℕ ↦ Ring.inverse ((N : ℝ) • (1 - R N))) atTop
      (𝓝 (Ring.inverse (γ • (1 : E →L[ℝ] E) - M))) :=
    hinv_cont.tendsto.comp (tendsto_nat_smul_one_sub_exp_op M γ)
  have hlim : Tendsto (fun N : ℕ ↦
      ((N : ℝ) * (1 - Real.exp (-γ * (N : ℝ)⁻¹))) •
        (Ring.inverse ((N : ℝ) • (1 - R N)) x))
      atTop (𝓝 (γ • (Ring.inverse (γ • (1 : E →L[ℝ] E) - M) x))) :=
    (tendsto_nat_mul_one_sub_exp_neg γ).smul ((evalX.continuous.tendsto _).comp hop_tend)
  rw [← smul_apply, hinv_eq] at hlim
  refine hK_closed.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hRN_unit : IsUnit (1 - R N) := isUnit_one_sub_of_norm_lt_one (hRN_norm N hN)
  rw [ringInverse_smul_of_isUnit hN_ne hRN_unit, smul_apply, smul_smul,
    mul_assoc, mul_comm (1 - Real.exp (-γ * (N : ℝ)⁻¹)), ← mul_assoc, mul_inv_cancel₀ hN_ne,
    one_mul]
  exact hstep_mem N hN

/-- **Resolvent Characterization of $\mathfrak{d}_{\mathcal{C}}$** (Proposition 131,
di Dio 2025 Prop. 6.2): for a convex subset $\mathcal{C} \subseteq \mathbb{R}[x_1,\dots,x_n]$
closed in the LF-topology, $A \in \mathfrak{d}$, and any covering family
$\{V_i\}_{i \in \mathbb{N}}$ of finite-dimensional $A$-invariant subspaces,
$A \in \mathfrak{d}_{\mathcal{C}}$ if and only if
for each $i$ there exists $\varepsilon_i > 0$ such that $(\mathrm{id} - \lambda A|_{V_i})^{-1}$
exists and preserves $\mathcal{C} \cap V_i$ for all $\lambda \in [0, \varepsilon_i)$. -/
theorem mem_coneGeneratorSet_iff_resolvent {C : Set (MvPolynomial (Fin n) ℝ)}
    (hC_conv : Convex ℝ C) (hC_closed : @IsClosed _ (polyLFTopology n ℝ) C)
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n)
    {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV_fin : ∀ i, FiniteDimensional ℝ (V i))
    (hV_cover : ∀ p : MvPolynomial (Fin n) ℝ, ∃ i, p ∈ V i)
    (hV_inv : ∀ i, ∀ p ∈ V i, A p ∈ V i) :
    A ∈ coneGeneratorSet C ↔
      ∀ i : ℕ, ∃ ε > (0 : ℝ), ∀ lam : ℝ, 0 ≤ lam → lam < ε →
        ∃ u : (Module.End ℝ (V i))ˣ,
          (u : Module.End ℝ (V i)) = 1 - lam • A.restrict (hV_inv i) ∧
          ∀ p : V i, p.1 ∈ C → (u.inv p).1 ∈ C := by
  constructor
  · intro hA_gen i
    have := hV_fin i
    let m := Module.finrank ℝ (V i)
    let _ : NormedAlgebra ℚ ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) := TauCeti.normedAlgebraRatOfReal
    let e : V i ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ (V i)).equivFun
    let φ : Module.End ℝ (V i) ≃ₐ[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :=
      { toFun L := (e.toLinearMap.comp (L.comp e.symm.toLinearMap)).toContinuousLinearMap
        invFun T := e.symm.toLinearMap.comp (T.toLinearMap.comp e.toLinearMap)
        left_inv L := by ext p; simp
        right_inv T := by ext x; simp
        map_mul' L₁ L₂ := by ext x; simp
        map_add' L₁ L₂ := by ext x; simp
        commutes' r := by ext x; simp }
    let M : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := φ (A.restrict (hV_inv i))
    let K : Set (Fin m → ℝ) := {x | ((e.symm x : V i) : Poly n) ∈ C}
    have hK_conv : Convex ℝ K := convex_preimage_equiv_of_convex hC_conv (V i) e
    have hK_closed : IsClosed K := isClosed_preimage_equiv_of_isClosed_polyLF hC_closed (V i) e
    have hsemi : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, NormedSpace.exp (t • M) x ∈ K := by
      intro t ht x hx
      have hfd := fdExp_restrict_eq_normedSpace_exp hA (V i) (hV_inv i) e t (e.symm x).2
      simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply] at hfd
      have hM : M = (e.toLinearMap.comp
          ((A.restrict (hV_inv i)).comp e.symm.toLinearMap)).toContinuousLinearMap := rfl
      change ((e.symm (NormedSpace.exp (t • M) x) : V i) : Poly n) ∈ C
      rw [hM, ← hfd]
      exact hA_gen.2 t ht ((e.symm x : V i) : Poly n) hx
    refine ⟨(‖M‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun lam hlam0 hlam_lt ↦ ?_⟩
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · exact ⟨1, LinearMap.ext fun p ↦ by simp, fun p hp ↦ hp⟩
    · obtain ⟨uM, huM_val, huM_mem⟩ :=
        resolvent_mem_of_semigroup_mem M hK_conv hK_closed hsemi hlam_pos hlam_lt
      let u : (Module.End ℝ (V i))ˣ := Units.map φ.symm.toMonoidHom uM
      refine ⟨u, ?_, fun p hp ↦ ?_⟩
      · change φ.symm (uM : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = 1 - lam • A.restrict (hV_inv i)
        rw [huM_val, map_sub, map_one, map_smul, φ.symm_apply_apply]
      · have hmem := huM_mem (e p) (by simpa [K] using hp)
        simpa [u, K, φ] using hmem
  · intro hres
    refine ⟨hA, fun t ht p hp ↦ ?_⟩
    obtain ⟨i, hpi⟩ := hV_cover p
    have := hV_fin i
    obtain ⟨ε, hε_pos, hi⟩ := hres i
    let m := Module.finrank ℝ (V i)
    let e : V i ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ (V i)).equivFun
    let K : Set (Fin m → ℝ) := {x | ((e.symm x : V i) : Poly n) ∈ C}
    have hK_closed : IsClosed K := isClosed_preimage_equiv_of_isClosed_polyLF hC_closed (V i) e
    have htend := (fdExp_taylor_euler_normed hA (V i) (hV_inv i) e t hpi).2.2
    have hmem_lim : e ⟨fdExp A hA t p, fdExp_mem_of_invariant hA (hV_inv i) t hpi⟩ ∈ K := by
      refine hK_closed.mem_of_tendsto htend ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (t / ε)
      filter_upwards [eventually_ge_atTop (max N 1)] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hk))
      have htk_lt : t / (k : ℝ) < ε := by
        have hgt : t / ε < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hk))
        rw [div_lt_iff₀ hk_pos]
        exact ((div_lt_iff₀ hε_pos).mp hgt).trans_eq (mul_comm _ _)
      obtain ⟨u, hu_val, hu_mem⟩ := hi (t / (k : ℝ)) (div_nonneg ht hk_pos.le) htk_lt
      have hpow_mem : ∀ j : ℕ, ((u.inv ^ j) ⟨p, hpi⟩).1 ∈ C := fun j ↦ by
        induction j with
        | zero => simpa using hp
        | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact hu_mem _ ih
      change ((e.symm (e (((Ring.inverse (1 - (t / (k : ℝ)) • A.restrict (hV_inv i))) ^ k)
          ⟨p, hpi⟩)) : V i) : Poly n) ∈ C
      rw [LinearEquiv.symm_apply_apply, ← hu_val, Ring.inverse_unit]
      exact hpow_mem k
    simpa [K] using hmem_lim

end ResolventCharacterization

/-! ### 3. Examples 132 (a)–(d) and Remark 6.4 (a)–(c) -/

section ExamplesAndRemark

private lemma poly_eq_sum_support {n : ℕ} (p : Poly n) :
    p = ∑ α ∈ p.support, p.coeff α • MvPolynomial.monomial α (1 : ℝ) := by
  ext β; rw [MvPolynomial.coeff_sum]
  by_cases hβ : β ∈ p.support
  · rw [Finset.sum_eq_single β (fun α _ h ↦ by simp [MvPolynomial.coeff_monomial, h])
      (fun hn ↦ absurd hβ hn)]; simp
  · rw [Finset.sum_eq_zero fun α hα ↦ by
      simp [MvPolynomial.coeff_monomial, show α ≠ β from fun h ↦ hβ (h ▸ hα)]]
    exact MvPolynomial.notMem_support_iff.mp hβ

private lemma fin1_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma X_pow_eq_monomial_single (m : ℕ) :
    (MvPolynomial.X (0 : Fin 1) ^ m : Poly 1) = MvPolynomial.monomial (Finsupp.single 0 m) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]
  simp

private lemma convex_posCone {n : ℕ} (K : Set (Fin n → ℝ)) :
    Convex ℝ (MvPolynomial.posCone K) := fun p hp q hq a b ha hb _ x hx ↦ by
  rw [map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_C]
  exact add_nonneg (mul_nonneg ha (hp x hx)) (mul_nonneg hb (hq x hx))

/-- Total degree bound for univariate monomials $x^m$. -/
theorem totalDegree_X_pow_le (m : ℕ) :
    (MvPolynomial.X (0 : Fin 1) ^ m : MvPolynomial (Fin 1) ℝ).totalDegree ≤ m := by
  rw [X_pow_eq_monomial_single]
  exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single (0 : Fin 1) m) (1 : ℝ)).trans
    (by simp)

private lemma pderiv_X_pow_zero (m : ℕ) :
    MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X (0 : Fin 1) ^ m : Poly 1) =
      (m : ℝ) • MvPolynomial.X (0 : Fin 1) ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, MvPolynomial.pderiv_X_self, ih, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ']
      simp only [MvPolynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

private lemma iterPDeriv_single_zero (k : ℕ) (p : Poly 1) :
    iterPDeriv (Finsupp.single (0 : Fin 1) k) p =
      ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ k) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finsupp.single (0 : Fin 1) (k + 1) = Finsupp.single 0 1 + Finsupp.single 0 k by
      rw [← Finsupp.single_add]; congr 1; omega]
    rw [iterPDeriv_add, iterPDeriv_single_one, ih, pow_succ', mul_apply_eq_comp]; rfl

private lemma pderiv_totalDegree_le (p : Poly 1) :
    (MvPolynomial.pderiv (0 : Fin 1) p).totalDegree ≤ p.totalDegree := by
  rw [← iterPDeriv_single_one]
  exact (totalDegree_iterPDeriv_le _ _).trans (Nat.sub_le _ _)

/-- Scalar multiplication $a \cdot \mathrm{id}$ preserves every degree subspace
`mvPolyDegreeLE 1 d`. -/
theorem smul_id_invariant_mvPolyDegreeLE (a : ℝ) (d : ℕ) :
    ∀ p ∈ mvPolyDegreeLE 1 d,
      (a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ))) p ∈ mvPolyDegreeLE 1 d :=
  fun _ hp ↦ (mvPolyDegreeLE 1 d).smul_mem a hp

/-- The partial derivative $\partial_x$ preserves every degree subspace `mvPolyDegreeLE 1 d`. -/
theorem pderiv_invariant_mvPolyDegreeLE (d : ℕ) :
    ∀ p ∈ mvPolyDegreeLE 1 d,
      (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap p ∈ mvPolyDegreeLE 1 d := fun p hp ↦
  mem_mvPolyDegreeLE_iff.mpr ((pderiv_totalDegree_le p).trans (mem_mvPolyDegreeLE_iff.mp hp))

/-- The second derivative $\partial_x^2$ preserves every degree subspace `mvPolyDegreeLE 1 d`. -/
theorem pderiv_sq_invariant_mvPolyDegreeLE (d : ℕ) :
    ∀ p ∈ mvPolyDegreeLE 1 d,
      (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) p) ∈ mvPolyDegreeLE 1 d := fun p hp ↦ by
  rw [sq, mul_apply_eq_comp]
  exact pderiv_invariant_mvPolyDegreeLE d _ (pderiv_invariant_mvPolyDegreeLE d p hp)

private lemma nilpotent_one_sub_unit {R : Type*} [Ring R] {x : R} {m : ℕ} (hx : x ^ m = 0) :
    ∃ u : Rˣ, (u : R) = 1 - x ∧ u.inv = ∑ k ∈ Finset.range m, x ^ k := by
  let s : R := ∑ k ∈ Finset.range m, x ^ k
  have hright : s * (1 - x) = 1 := by rw [geom_sum_mul_neg, hx, sub_zero]
  have hleft : (1 - x) * s = 1 := by
    calc (1 - x) * s = -((x - 1) * s) := by rw [← neg_mul, neg_sub]
      _ = -(x ^ m - 1) := by rw [mul_geom_sum]
      _ = 1 := by rw [hx, zero_sub, neg_neg]
  exact ⟨⟨1 - x, s, hleft, hright⟩, rfl, rfl⟩

/-! #### Example (a) and Remark 6.4 (a): Scalar Multiplication $A = a \cdot \mathrm{id}$ -/

/-- **Examples 132 (a)**: scalar multiplication $a \cdot \mathrm{id}$
generates a positivity preserving semigroup for every $a \in \mathbb{R}$. -/
theorem smul_id_mem_posGeneratorSet (a : ℝ) :
    a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ)) ∈ posGeneratorSet 1 := by
  have hmem : a • (1 : PolyEnd 1) ∈ fdSet 1 := smul_mem_fdSet a one_mem_fdSet
  refine ⟨hmem, fun t _ f hf x _ ↦ ?_⟩
  have hexp : fdExp (a • (1 : PolyEnd 1)) hmem t = Real.exp (t * a) • 1 :=
    (fdExp_smul_gen (n := 1) one_mem_fdSet a t).trans (fdExp_one_op (t * a))
  change 0 ≤ MvPolynomial.eval x (fdExp (a • (1 : PolyEnd 1)) hmem t f)
  rw [hexp, LinearMap.smul_apply, one_apply_eq_self, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C]
  exact mul_nonneg (Real.exp_pos _).le (hf x trivial)

/-- **Examples 132 (a)** resolvent formula: on `mvPolyDegreeLE 1 d`,
whenever $1 - \lambda a > 0$, $\mathrm{id} - \lambda (a \cdot \mathrm{id})$ is invertible and its
inverse multiplies by $(1 - \lambda a)^{-1} > 0$, preserving $\mathrm{Pos}(\mathbb{R})$. -/
theorem smul_id_resolvent_preserves_posCone (a : ℝ) (d : ℕ) {lam : ℝ} (hpos : 0 < 1 - lam * a) :
    ∃ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
      (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
        1 - lam • (a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ))).restrict
          (smul_id_invariant_mvPolyDegreeLE a d) ∧
      u.inv = (1 - lam * a)⁻¹ • 1 ∧
      ∀ p : mvPolyDegreeLE 1 d, p.1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) →
        (u.inv p).1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) := by
  let c : ℝ := 1 - lam * a
  have hc_ne : c ≠ 0 := hpos.ne'
  let u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ :=
    { val := c • 1
      inv := c⁻¹ • 1
      val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul, one_mul]
      inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc_ne, one_smul, one_mul] }
  refine ⟨u, ?_, rfl, fun p hp ↦ ?_⟩
  · refine LinearMap.ext fun ⟨q, hq⟩ ↦ Subtype.ext ?_
    change c • q = q - lam • (a • q)
    simp [c, sub_smul, smul_smul]
  · change ((c⁻¹ • p : mvPolyDegreeLE 1 d) : Poly 1) ∈ MvPolynomial.posCone Set.univ
    rw [Submodule.coe_smul_of_tower]
    exact MvPolynomial.smul_mem_posCone (inv_pos.mpr hpos).le hp

/-- **Examples 132 (a)** ($a > 0$ case): for $a > 0$, the resolvent
preserves $\mathrm{Pos}(\mathbb{R}) \cap \mathbb{R}[x]_{\le d}$ for all $\lambda < a^{-1}$. -/
theorem smul_id_resolvent_preserves_posCone_of_pos {a : ℝ} (ha : 0 < a) (d : ℕ) {lam : ℝ}
    (hlam : lam < a⁻¹) :
    ∃ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
      (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
        1 - lam • (a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ))).restrict
          (smul_id_invariant_mvPolyDegreeLE a d) ∧
      ∀ p : mvPolyDegreeLE 1 d, p.1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) →
        (u.inv p).1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) := by
  have h1 : lam * a < 1 := by
    have h := mul_lt_mul_of_pos_right hlam ha; rwa [inv_mul_cancel₀ ha.ne'] at h
  obtain ⟨u, hu1, _, hu3⟩ := smul_id_resolvent_preserves_posCone a d (sub_pos.mpr h1)
  exact ⟨u, hu1, hu3⟩

/-- **Examples 132 (a)** ($a \le 0$ case): for $a \le 0$, the resolvent
preserves $\mathrm{Pos}(\mathbb{R}) \cap \mathbb{R}[x]_{\le d}$ for all $\lambda \ge 0$. -/
theorem smul_id_resolvent_preserves_posCone_of_nonpos {a : ℝ} (ha : a ≤ 0) (d : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
      (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
        1 - lam • (a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ))).restrict
          (smul_id_invariant_mvPolyDegreeLE a d) ∧
      ∀ p : mvPolyDegreeLE 1 d, p.1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) →
        (u.inv p).1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) := by
  have hpos : 0 < 1 - lam * a := by nlinarith
  obtain ⟨u, hu1, _, hu3⟩ := smul_id_resolvent_preserves_posCone a d hpos
  exact ⟨u, hu1, hu3⟩

/-- **Remark 6.4 (a)**: for $a > 0$, the resolvent interval $[0, a^{-1})$ on `mvPolyDegreeLE 1 d`
cannot be extended to $\lambda = a^{-1}$ (where $\mathrm{id} - a^{-1}(a\cdot\mathrm{id}) = 0$ is
not invertible) or to any $\lambda > a^{-1}$ (where the inverse maps
$1 \in \mathrm{Pos}(\mathbb{R})$ to a strictly negative constant). -/
theorem smul_id_resolvent_sharp {a : ℝ} (ha : 0 < a) (d : ℕ) :
    (¬ IsUnit (1 - a⁻¹ • (a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ))).restrict
        (smul_id_invariant_mvPolyDegreeLE a d))) ∧
      ∀ lam : ℝ, a⁻¹ < lam →
        ∀ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
          (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
            1 - lam • (a • (LinearMap.id : Module.End ℝ (MvPolynomial (Fin 1) ℝ))).restrict
              (smul_id_invariant_mvPolyDegreeLE a d) →
          ∃ p : mvPolyDegreeLE 1 d,
            p.1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) ∧
            (u.inv p).1 ∉ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) := by
  have h1mem : (1 : Poly 1) ∈ mvPolyDegreeLE 1 d := by
    rw [mem_mvPolyDegreeLE_iff, MvPolynomial.totalDegree_one]; exact Nat.zero_le d
  constructor
  · intro ⟨u, hu⟩
    have hzero : (u : Module.End ℝ (mvPolyDegreeLE 1 d)) = 0 := by
      rw [hu]; refine LinearMap.ext fun ⟨q, hq⟩ ↦ Subtype.ext ?_
      change q - a⁻¹ • (a • q) = 0
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, sub_self]
    have h1eq : (⟨1, h1mem⟩ : mvPolyDegreeLE 1 d) = 0 := by
      have := congrArg (fun L : Module.End ℝ (mvPolyDegreeLE 1 d) ↦ L ⟨1, h1mem⟩) u.inv_val
      rw [hzero, mul_zero, LinearMap.zero_apply, one_apply_eq_self] at this
      exact this.symm
    exact one_ne_zero (congrArg Subtype.val h1eq)
  · intro lam hlam u hu
    have hneg : 1 - lam * a < 0 := sub_neg.mpr ((inv_lt_iff_one_lt_mul₀ ha).mp hlam)
    refine ⟨⟨1, h1mem⟩, fun _ _ ↦ by simp, fun hmem ↦ ?_⟩
    have hu_eq : (u : Module.End ℝ (mvPolyDegreeLE 1 d)) = (1 - lam * a) • 1 := by
      rw [hu]; refine LinearMap.ext fun ⟨q, hq⟩ ↦ Subtype.ext ?_
      change q - lam • (a • q) = (1 - lam * a) • q
      rw [sub_smul, one_smul, smul_smul]
    have hinv_eq : u.inv = (1 - lam * a)⁻¹ • 1 := by
      have h1 : ((1 - lam * a)⁻¹ • (1 : Module.End ℝ (mvPolyDegreeLE 1 d))) *
          (u : Module.End ℝ (mvPolyDegreeLE 1 d)) = 1 := by
        rw [hu_eq, smul_mul_smul_comm, inv_mul_cancel₀ hneg.ne, one_smul, one_mul]
      have h2 := congrArg (· * u.inv) h1
      rw [mul_assoc, u.val_inv, mul_one, one_mul] at h2
      exact h2.symm
    have hpos0 := hmem 0 trivial
    rw [hinv_eq, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul_of_tower,
      MvPolynomial.smul_eq_C_mul, map_mul, map_one, mul_one, MvPolynomial.eval_C] at hpos0
    exact not_lt.mpr hpos0 (inv_lt_zero.mpr hneg)

/-! #### Moment Sequence of Factorials $(k!)_{k \in \mathbb{N}_0}$ via Exponential Measure -/

private def expMeasure1 : Measure (Fin 1 → ℝ) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-t)))
    |>.map (fun t : ℝ ↦ fun _ : Fin 1 ↦ t)

private lemma isFiniteMeasure_expMeasure1 : IsFiniteMeasure expMeasure1 := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) volume := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have : IsFiniteMeasure
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (Real.exp (-t)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ (Real.exp_pos _).le)).mp
      h1.hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

/-- The factorial sequence $(k!)_{k \in \mathbb{N}_0}$ is an $\mathbb{R}$-moment sequence,
represented by the exponential measure $e^{-t}\,\mathrm{d}t$ on $(0, \infty)$. -/
theorem isMvMomentSeq_factorial1 :
    IsMvMomentSeq (Set.univ : Set (Fin 1 → ℝ)) (fun α : Fin 1 →₀ ℕ ↦ ((α 0).factorial : ℝ)) := by
  have : IsFiniteMeasure expMeasure1 := isFiniteMeasure_expMeasure1
  rw [isMvMomentSeq_iff_exists_monomial_measure]
  refine ⟨expMeasure1, inferInstance, inferInstance, by simp, fun α ↦ ?_⟩
  let e : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t
  have he_meas : Measurable e := (continuous_pi fun _ ↦ continuous_id).measurable
  let μ₀ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-t)))
  have hgam_int : Integrable (fun x : ℝ ↦ Real.exp (-x) * x ^ (α 0))
      (volume.restrict (Set.Ioi 0)) := by
    have h := Real.GammaIntegral_convergent (s := (α 0 : ℝ) + 1) (by positivity)
    exact h.congr_fun (fun x _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi
  have hgam_eq : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (α 0) = ((α 0).factorial : ℝ) := by
    have h := Real.Gamma_eq_integral (s := (α 0 : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h
    rw [h]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [Real.rpow_natCast]
  have hmeas_dens : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  have hlt_top : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (Real.exp (-t)) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal : ∀ t : ℝ, (ENNReal.ofReal (Real.exp (-t))).toReal = Real.exp (-t) :=
    fun t ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hint_μ₀ : Integrable (fun t : ℝ ↦ t ^ (α 0)) μ₀ := by
    rw [integrable_withDensity_iff hmeas_dens hlt_top]
    exact hgam_int.congr (Eventually.of_forall fun t ↦ by dsimp only; rw [htoReal, mul_comm])
  have hprod_eq : ∀ y : Fin 1 → ℝ, (∏ i : Fin 1, y i ^ α i) = y 0 ^ α 0 :=
    fun y ↦ Fin.prod_univ_one _
  have hcont : Continuous (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, y i ^ α i) := by fun_prop
  constructor
  · exact (integrable_map_measure hcont.aestronglyMeasurable he_meas.aemeasurable).mpr
      (by simpa [Function.comp_def, e, hprod_eq] using hint_μ₀)
  · rw [expMeasure1, integral_map he_meas.aemeasurable hcont.aestronglyMeasurable]
    simp only [e, hprod_eq]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens hlt_top]
    simpa [htoReal, smul_eq_mul] using hgam_eq

/-! #### Example (b): First Derivative $A = \partial_x$ -/

/-- The global resolvent operator $(\mathrm{id} - \lambda \partial_x)^{-1} =
\sum_{k=0}^{\infty} \lambda^k \partial_x^k$ on $\mathbb{R}[x]$. -/
@[nolint defsWithUnderscore]
def pderivResolvent (lam : ℝ) : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  diffOpOfCoeffs (fun α : Fin 1 →₀ ℕ ↦ MvPolynomial.C (lam ^ (α 0)))

/-- Definitional expansion of `pderivResolvent`. -/
theorem pderivResolvent_def (lam : ℝ) :
    pderivResolvent lam =
      diffOpOfCoeffs (fun α : Fin 1 →₀ ℕ ↦ MvPolynomial.C (lam ^ (α 0))) := by rfl

/-- On any $p \in \mathbb{R}[x]_{\le d}$, `pderivResolvent lam` agrees with the finite geometric
sum $\sum_{k=0}^d \lambda^k \partial_x^k p$. -/
theorem pderivResolvent_eq_finset_sum (lam : ℝ) {d : ℕ} {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ d) :
    pderivResolvent lam p =
      ∑ k ∈ Finset.range (d + 1),
        lam ^ k • ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ k) p := by
  rw [pderivResolvent_def, diffOpOfCoeffs_eq_sum_le _ p hp]
  refine Finset.sum_nbij' (fun α ↦ α 0) (fun k ↦ Finsupp.single 0 k)
    (fun α hα ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have h := mem_multiIndexLe.mp hα
      rwa [multiDeg_eq_sum, Fin.sum_univ_one] at h)))
    (fun k hk ↦ mem_multiIndexLe.mpr (by
      rw [multiDeg_single]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (fun α _ ↦ (fin1_eq_single α).symm) (fun k _ ↦ by simp) (fun α _ ↦ ?_)
  conv_lhs => rw [fin1_eq_single α]
  simp only [Finsupp.single_eq_same, iterPDeriv_single_zero, MvPolynomial.smul_eq_C_mul]

/-- **Examples 132 (b)** resolvent positivity: for every $\lambda \in
\mathbb{R}$, `pderivResolvent lam` is a positivity preserver via the Hadamard product of
$(k!)$ and $(\lambda^k)$. -/
theorem isPositivityPreserver_pderivResolvent (lam : ℝ) :
    IsPositivityPreserver (pderivResolvent lam) := by
  rw [pderivResolvent_def, isPositivityPreserver_diffOpOfCoeffs_iff]
  intro y
  have hseq : (fun α : Fin 1 →₀ ℕ ↦
      (multiFactorial α : ℝ) * MvPolynomial.eval y (MvPolynomial.C (lam ^ α 0))) =
      fun α ↦ ((α 0).factorial : ℝ) * (∏ i : Fin 1, (fun _ : Fin 1 ↦ lam) i ^ α i) := by
    funext α; simp [multiFactorial_def]
  rw [hseq]
  exact isMvMomentSeq_mul isMvMomentSeq_factorial1 (isMvMomentSeq_dirac (fun _ ↦ lam))

/-- **Examples 132 (b)**: for every $d \in \mathbb{N}$ and every
$\lambda \in \mathbb{R}$, $(\mathrm{id} - \lambda \partial_x|_{\mathbb{R}[x]_{\le d}})^{-1}$
exists, equals $\sum_{k=0}^d \lambda^k \partial_x^k$, and preserves $\mathrm{Pos}(\mathbb{R})$. -/
theorem pderiv_resolvent_preserves_posCone (d : ℕ) (lam : ℝ) :
    ∃ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
      (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
        1 - lam • (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap.restrict
          (pderiv_invariant_mvPolyDegreeLE d) ∧
      u.inv = ∑ k ∈ Finset.range (d + 1),
        lam ^ k •
          ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap.restrict
            (pderiv_invariant_mvPolyDegreeLE d)) ^ k ∧
      ∀ p : mvPolyDegreeLE 1 d, p.1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) →
        (u.inv p).1 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) := by
  let D : Module.End ℝ (mvPolyDegreeLE 1 d) :=
    (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap.restrict (pderiv_invariant_mvPolyDegreeLE d)
  have hD_pow : ∀ (k : ℕ) (p : mvPolyDegreeLE 1 d),
      ((D ^ k) p : Poly 1) =
        (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ k) p.1) := fun k p ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change MvPolynomial.pderiv 0 ((D ^ k) p).1 = _
      rw [ih]; rfl
  have hnil : (lam • D) ^ (d + 1) = 0 := by
    rw [smul_pow]
    refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, hD_pow, ← iterPDeriv_single_zero,
      iterPDeriv_eq_zero_of_totalDegree_lt (by
        rw [multiDeg_single]; exact Nat.lt_succ_of_le (mem_mvPolyDegreeLE_iff.mp hp)), smul_zero]
    rfl
  obtain ⟨u, hu1, hu2⟩ := nilpotent_one_sub_unit (R := Module.End ℝ (mvPolyDegreeLE 1 d)) hnil
  have hu2' : u.inv = ∑ k ∈ Finset.range (d + 1), lam ^ k • D ^ k := by
    rw [hu2]; exact Finset.sum_congr rfl fun k _ ↦ smul_pow lam D k
  refine ⟨u, hu1, hu2', fun p hp ↦ ?_⟩
  have hval : ((u.inv p : mvPolyDegreeLE 1 d) : Poly 1) = pderivResolvent lam p.1 := by
    rw [hu2', pderivResolvent_eq_finset_sum lam (mem_mvPolyDegreeLE_iff.mp p.2)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hD_pow]
  rw [hval]
  exact isPositivityPreserver_pderivResolvent lam p.1 hp

/-- **Examples 132 (b)**: $\partial_x \in \mathfrak{d}_+$. -/
theorem pderiv_mem_posGeneratorSet :
    (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∈ posGeneratorSet 1 := by
  have hfd : (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∈ fdSet 1 :=
    preserves_totalDegree_mem_fdSet fun d p hp ↦ (pderiv_totalDegree_le p).trans hp
  rw [posGeneratorSet_def, mem_coneGeneratorSet_iff_resolvent
    (convex_posCone Set.univ) (isClosed_posCone_polyLF_real Set.univ) hfd
    (fun d ↦ finiteDimensional_mvPolyDegreeLE 1 d)
    (fun p ↦ ⟨p.totalDegree, mem_mvPolyDegreeLE_iff.mpr le_rfl⟩)
    pderiv_invariant_mvPolyDegreeLE]
  intro d
  refine ⟨1, zero_lt_one, fun lam _ _ ↦ ?_⟩
  obtain ⟨u, hu1, _, hu3⟩ := pderiv_resolvent_preserves_posCone d lam
  exact ⟨u, hu1, hu3⟩

/-- **Examples 132 (b)**: $-\partial_x \in \mathfrak{d}_+$. -/
theorem neg_pderiv_mem_posGeneratorSet :
    -(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∈ posGeneratorSet 1 := by
  have hfd : (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ∈ fdSet 1 :=
    preserves_totalDegree_mem_fdSet fun d p hp ↦ (pderiv_totalDegree_le p).trans hp
  have hneg_inv : ∀ d, ∀ p ∈ mvPolyDegreeLE 1 d,
      (-(MvPolynomial.pderiv (0 : Fin 1)).toLinearMap) p ∈ mvPolyDegreeLE 1 d :=
    fun d p hp ↦ (mvPolyDegreeLE 1 d).neg_mem (pderiv_invariant_mvPolyDegreeLE d p hp)
  rw [posGeneratorSet_def, mem_coneGeneratorSet_iff_resolvent
    (convex_posCone Set.univ) (isClosed_posCone_polyLF_real Set.univ)
    (neg_mem_fdSet hfd) (fun d ↦ finiteDimensional_mvPolyDegreeLE 1 d)
    (fun p ↦ ⟨p.totalDegree, mem_mvPolyDegreeLE_iff.mpr le_rfl⟩) hneg_inv]
  intro d
  refine ⟨1, zero_lt_one, fun lam _ _ ↦ ?_⟩
  obtain ⟨u, hu1, _, hu3⟩ := pderiv_resolvent_preserves_posCone d (-lam)
  refine ⟨u, ?_, hu3⟩
  rw [hu1]; refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
  change p - (-lam) • MvPolynomial.pderiv 0 p = p - lam • (-MvPolynomial.pderiv 0 p)
  rw [neg_smul, smul_neg]

/-! #### Example (c) and Remark 6.4 (b): Second Derivative $A = \partial_x^2$ -/

/-- The global resolvent operator $(\mathrm{id} - \lambda \partial_x^2)^{-1} =
\sum_{k=0}^{\infty} \lambda^k \partial_x^{2k}$ on $\mathbb{R}[x]$. -/
@[nolint defsWithUnderscore]
def pderivSqResolvent (lam : ℝ) : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  diffOpOfCoeffs (fun α : Fin 1 →₀ ℕ ↦
    MvPolynomial.C (if Even (α 0) then lam ^ (α 0 / 2) else 0))

/-- Definitional expansion of `pderivSqResolvent`. -/
theorem pderivSqResolvent_def (lam : ℝ) :
    pderivSqResolvent lam =
      diffOpOfCoeffs (fun α : Fin 1 →₀ ℕ ↦
        MvPolynomial.C (if Even (α 0) then lam ^ (α 0 / 2) else 0)) := by rfl

/-- On any $p \in \mathbb{R}[x]_{\le d}$, `pderivSqResolvent lam` agrees with
$\sum_{k=0}^d \lambda^k (\partial_x^2)^k p$. -/
theorem pderivSqResolvent_eq_finset_sum (lam : ℝ) {d : ℕ} {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ d) :
    pderivSqResolvent lam p =
      ∑ k ∈ Finset.range (d + 1),
        lam ^ k • (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) ^ k) p := by
  rw [pderivSqResolvent_def,
    diffOpOfCoeffs_eq_sum_le _ p (hp.trans (Nat.le_mul_of_pos_left d (by decide : 0 < 2)))]
  have h1 : (∑ α ∈ multiIndexLe 1 (2 * d),
      MvPolynomial.C (if Even (α 0) then lam ^ (α 0 / 2) else 0) * iterPDeriv α p) =
      ∑ m ∈ Finset.range (2 * d + 1),
        (if Even m then lam ^ (m / 2) else 0) •
          ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ m) p := by
    refine Finset.sum_nbij' (fun α ↦ α 0) (fun m ↦ Finsupp.single 0 m)
      (fun α hα ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have h := mem_multiIndexLe.mp hα
        rwa [multiDeg_eq_sum, Fin.sum_univ_one] at h)))
      (fun m hm ↦ mem_multiIndexLe.mpr (by
        rw [multiDeg_single]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
      (fun α _ ↦ (fin1_eq_single α).symm) (fun m _ ↦ by simp) (fun α _ ↦ ?_)
    conv_lhs => rw [fin1_eq_single α]
    simp only [Finsupp.single_eq_same, iterPDeriv_single_zero, MvPolynomial.smul_eq_C_mul]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * d + 1)) Even]
  have hodd : (∑ m ∈ (Finset.range (2 * d + 1)).filter (fun m ↦ ¬ Even m),
      (if Even m then lam ^ (m / 2) else 0) •
        ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ m) p) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]
  rw [hodd, add_zero]
  refine Finset.sum_nbij' (fun m ↦ m / 2) (fun k ↦ 2 * k)
    (fun m hm ↦ Finset.mem_range.mpr (by
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega))
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have hlt := Finset.mem_range.mp hk; omega), even_two_mul k⟩)
    (fun m hm ↦ by obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hm).2; omega)
    (fun k _ ↦ by omega)
    (fun m hm ↦ ?_)
  obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hm).2
  have hev : Even (k + k) := ⟨k, rfl⟩
  simp only [hev, ↓reduceIte, show (k + k) / 2 = k by omega, ← pow_mul, two_mul]

private lemma isMvMomentSeq_evenPow {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMvMomentSeq (Set.univ : Set (Fin 1 → ℝ))
      (fun α : Fin 1 →₀ ℕ ↦ if Even (α 0) then lam ^ (α 0 / 2) else 0) := by
  let a : Fin 1 → ℝ := fun _ ↦ Real.sqrt lam
  let μ : Measure (Fin 1 → ℝ) :=
    (ENNReal.ofReal (1 / 2)) • Measure.dirac (-a) +
      (ENNReal.ofReal (1 / 2)) • Measure.dirac a
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  rw [isMvMomentSeq_iff_exists_monomial_measure]
  refine ⟨μ, inferInstance, inferInstance, by simp, fun α ↦ ?_⟩
  have hprod : ∀ y : Fin 1 → ℝ, (∏ i : Fin 1, y i ^ α i) = y 0 ^ α 0 :=
    fun y ↦ Fin.prod_univ_one _
  have hint1 : Integrable (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, y i ^ α i)
      ((ENNReal.ofReal (1 / 2)) • Measure.dirac (-a)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, y i ^ α i)
      ((ENNReal.ofReal (1 / 2)) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint1.add_measure hint2, ?_⟩
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  simp only [hprod, Pi.neg_apply, smul_eq_mul, a]
  by_cases hev : Even (α 0)
  · simp only [hev, ↓reduceIte]
    obtain ⟨k, hk⟩ := hev
    rw [hk, show (k + k) / 2 = k by omega, ← two_mul, pow_mul, pow_mul, neg_sq, Real.sq_sqrt hlam]
    ring
  · simp only [hev, ↓reduceIte]
    rw [(Nat.not_even_iff_odd.mp hev).neg_pow]
    ring

/-- **Examples 132 (c)** resolvent positivity: for every $\lambda \ge 0$,
`pderivSqResolvent lam` is a positivity preserver via the Hadamard product of $(k!)$ with the
symmetric two-point measure
$\frac{1}{2}\delta_{-\sqrt{\lambda}} + \frac{1}{2}\delta_{\sqrt{\lambda}}$. -/
theorem isPositivityPreserver_pderivSqResolvent {lam : ℝ} (hlam : 0 ≤ lam) :
    IsPositivityPreserver (pderivSqResolvent lam) := by
  rw [pderivSqResolvent_def, isPositivityPreserver_diffOpOfCoeffs_iff]
  intro y
  have hseq : (fun α : Fin 1 →₀ ℕ ↦
      (multiFactorial α : ℝ) *
        MvPolynomial.eval y (MvPolynomial.C (if Even (α 0) then lam ^ (α 0 / 2) else 0))) =
      fun α ↦ ((α 0).factorial : ℝ) * (if Even (α 0) then lam ^ (α 0 / 2) else 0) := by
    funext α; simp [multiFactorial_def]
  rw [hseq]
  exact isMvMomentSeq_mul isMvMomentSeq_factorial1 (isMvMomentSeq_evenPow hlam)

/-- **Examples 132 (c)**: for every $d \in \mathbb{N}$ and $\lambda \in
\mathbb{R}$, $(\mathrm{id} - \lambda \partial_x^2|_{\mathbb{R}[x]_{\le d}})^{-1}$ exists and equals
$\sum_{k=0}^d \lambda^k \partial_x^{2k}$; for $\lambda \ge 0$ it preserves
$\mathrm{Pos}(\mathbb{R})$. -/
theorem pderiv_sq_resolvent_eq (d : ℕ) (lam : ℝ) :
    ∃ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
      (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
        1 - lam • (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2).restrict
          (pderiv_sq_invariant_mvPolyDegreeLE d)) ∧
      u.inv = ∑ k ∈ Finset.range (d + 1),
        lam ^ k •
          ((((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2).restrict
            (pderiv_sq_invariant_mvPolyDegreeLE d)) ^ k) ∧
      ∀ p : mvPolyDegreeLE 1 d, (u.inv p).1 = pderivSqResolvent lam p.1 := by
  let D2 : Module.End ℝ (mvPolyDegreeLE 1 d) :=
    (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2).restrict
      (pderiv_sq_invariant_mvPolyDegreeLE d))
  have hD2_pow : ∀ (k : ℕ) (p : mvPolyDegreeLE 1 d),
      ((D2 ^ k) p : Poly 1) =
        ((((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) ^ k) p.1) := fun k p ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) ((D2 ^ k) p).1) = _
      rw [ih]
  have hnil : (lam • D2) ^ (d + 1) = 0 := by
    rw [smul_pow]
    refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, hD2_pow, ← pow_mul,
      ← iterPDeriv_single_zero, iterPDeriv_eq_zero_of_totalDegree_lt (by
        rw [multiDeg_single]; dsimp only; have := mem_mvPolyDegreeLE_iff.mp hp; omega), smul_zero]
    rfl
  obtain ⟨u, hu1, hu2⟩ := nilpotent_one_sub_unit (R := Module.End ℝ (mvPolyDegreeLE 1 d)) hnil
  have hu2' : u.inv = ∑ k ∈ Finset.range (d + 1), lam ^ k • D2 ^ k := by
    rw [hu2]; exact Finset.sum_congr rfl fun k _ ↦ smul_pow lam D2 k
  refine ⟨u, hu1, hu2', fun p ↦ ?_⟩
  rw [hu2', pderivSqResolvent_eq_finset_sum lam (mem_mvPolyDegreeLE_iff.mp p.2)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hD2_pow]

/-- **Examples 132 (c)**: $\partial_x^2 \in \mathfrak{d}_+$. -/
theorem pderiv_sq_mem_posGeneratorSet :
    ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) ∈ posGeneratorSet 1 := by
  have hfd : ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) ∈ fdSet 1 :=
    preserves_totalDegree_mem_fdSet fun d p hp ↦
      mem_mvPolyDegreeLE_iff.mp
        (pderiv_sq_invariant_mvPolyDegreeLE d p (mem_mvPolyDegreeLE_iff.mpr hp))
  rw [posGeneratorSet_def, mem_coneGeneratorSet_iff_resolvent
    (convex_posCone Set.univ) (isClosed_posCone_polyLF_real Set.univ) hfd
    (fun d ↦ finiteDimensional_mvPolyDegreeLE 1 d)
    (fun p ↦ ⟨p.totalDegree, mem_mvPolyDegreeLE_iff.mpr le_rfl⟩)
    pderiv_sq_invariant_mvPolyDegreeLE]
  intro d
  refine ⟨1, zero_lt_one, fun lam hlam0 _ ↦ ?_⟩
  obtain ⟨u, hu1, _, hu3⟩ := pderiv_sq_resolvent_eq d lam
  exact ⟨u, hu1, fun p hp ↦ by rw [hu3]; exact isPositivityPreserver_pderivSqResolvent hlam0 p.1 hp⟩

/-- **Remark 6.4 (b)**: for every $\lambda \in \mathbb{R}$,
$(\mathrm{id} - \lambda \partial_x^2)^{-1}(x^2) = x^2 + 2\lambda$. -/
theorem pderivSqResolvent_X_sq (lam : ℝ) :
    pderivSqResolvent lam (MvPolynomial.X (0 : Fin 1) ^ 2) =
      MvPolynomial.X (0 : Fin 1) ^ 2 + MvPolynomial.C (2 * lam) := by
  rw [pderivSqResolvent_eq_finset_sum lam (totalDegree_X_pow_le 2)]
  have hD1 : (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap (MvPolynomial.X 0 ^ 2) =
      MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 := by
    change MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2) = _
    rw [pderiv_X_pow_zero, MvPolynomial.smul_eq_C_mul]; simp
  have hD2 : ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) (MvPolynomial.X 0 ^ 2) =
      MvPolynomial.C (2 : ℝ) := by
    rw [sq, mul_apply_eq_comp, hD1]
    change MvPolynomial.pderiv 0 (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0) = _
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, mul_zero, mul_one,
      add_zero]
  have hD4 : (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ 2) ^ 2)
      (MvPolynomial.X (0 : Fin 1) ^ 2 : Poly 1) = 0 := by
    rw [sq, mul_apply_eq_comp, hD2, sq, mul_apply_eq_comp]
    change (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 0 (MvPolynomial.C (2 : ℝ))) = 0
    rw [MvPolynomial.pderiv_C, map_zero]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, one_apply_eq_self, hD2, hD4, MvPolynomial.smul_eq_C_mul]
  rw [← MvPolynomial.C_mul, mul_comm lam (2 : ℝ), map_one, one_mul, mul_zero, add_zero]

/-- **Remark 6.4 (b)**: for every $\lambda < 0$, `pderivSqResolvent lam ∉ posPreserverSet 1`,
since $(\mathrm{id} - \lambda\partial_x^2)^{-1}(x^2) = x^2 + 2\lambda$ is negative at $x = 0$. -/
theorem pderivSqResolvent_notMem_posPreserverSet_of_neg {lam : ℝ} (hlam : lam < 0) :
    pderivSqResolvent lam ∉ posPreserverSet 1 := by
  intro hmem
  have hx2 : MvPolynomial.X (0 : Fin 1) ^ 2 ∈ MvPolynomial.posCone (Set.univ : Set (Fin 1 → ℝ)) :=
    fun x _ ↦ by rw [map_pow]; exact sq_nonneg _
  have h0 := hmem (MvPolynomial.X 0 ^ 2) hx2 0 trivial
  rw [pderivSqResolvent_X_sq, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Pi.zero_apply] at h0
  nlinarith

/-! #### Example (d) and Remark 6.4 (c): Euler Operator $A = x \partial_x$ -/

/-- The univariate Euler operator $x \partial_x : \mathbb{R}[x] \to \mathbb{R}[x]$
(Examples 132 (d)). -/
@[nolint defsWithUnderscore]
def eulerDeriv1 : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X (0 : Fin 1))).comp
    (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap

/-- Definitional expansion of `eulerDeriv1`. -/
theorem eulerDeriv1_def :
    eulerDeriv1 =
      (LinearMap.mulLeft ℝ (MvPolynomial.X (0 : Fin 1))).comp
        (MvPolynomial.pderiv (0 : Fin 1)).toLinearMap := by rfl

/-- Application formula for `eulerDeriv1`. -/
@[simp, grind =]
theorem eulerDeriv1_apply (p : MvPolynomial (Fin 1) ℝ) :
    eulerDeriv1 p = MvPolynomial.X 0 * MvPolynomial.pderiv 0 p := by rfl

/-- Monomial eigenfunction identity $x \partial_x (x^m) = m \cdot x^m$. -/
theorem eulerDeriv1_X_pow (m : ℕ) :
    eulerDeriv1 (MvPolynomial.X (0 : Fin 1) ^ m) =
      (m : ℝ) • (MvPolynomial.X (0 : Fin 1) ^ m) := by
  rw [eulerDeriv1_apply, pderiv_X_pow_zero]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ']

/-- Monomial eigenfunction identity for `eulerDeriv1` on `monomial (Finsupp.single 0 m) 1`. -/
theorem eulerDeriv1_monomial_one (m : ℕ) :
    eulerDeriv1 (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) m) (1 : ℝ)) =
      (m : ℝ) • MvPolynomial.monomial (Finsupp.single (0 : Fin 1) m) (1 : ℝ) := by
  rw [← X_pow_eq_monomial_single]
  exact eulerDeriv1_X_pow m

/-- `eulerDeriv1` preserves every degree-bounded subspace `mvPolyDegreeLE 1 d`. -/
theorem eulerDeriv1_invariant_mvPolyDegreeLE (d : ℕ) :
    ∀ p ∈ mvPolyDegreeLE 1 d, eulerDeriv1 p ∈ mvPolyDegreeLE 1 d := by
  intro p hp
  rw [poly_eq_sum_support p, map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  rw [map_smul, fin1_eq_single α, eulerDeriv1_monomial_one]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_mvPolyDegreeLE_iff.mpr ?_))
  have hle : (α.sum fun _ e ↦ e) ≤ d :=
    (MvPolynomial.le_totalDegree hα).trans (mem_mvPolyDegreeLE_iff.mp hp)
  have ha0 : α 0 = α.sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
  rw [← X_pow_eq_monomial_single]
  exact (totalDegree_X_pow_le (α 0)).trans (ha0 ▸ hle)

/-- The Euler operator $x \partial_x$ belongs to $\mathfrak{d}$. -/
theorem eulerDeriv1_mem_fdSet : eulerDeriv1 ∈ fdSet 1 :=
  preserves_totalDegree_mem_fdSet fun d p hp ↦
    mem_mvPolyDegreeLE_iff.mp
      (eulerDeriv1_invariant_mvPolyDegreeLE d p (mem_mvPolyDegreeLE_iff.mpr hp))

/-- Monomial action of the Euler semigroup: $e^{t x\partial_x} x^m = e^{m t} x^m$. -/
theorem fdExp_eulerDeriv1_X_pow (t : ℝ) (m : ℕ) :
    fdExp eulerDeriv1 eulerDeriv1_mem_fdSet t (MvPolynomial.X (0 : Fin 1) ^ m) =
      Real.exp ((m : ℝ) * t) • (MvPolynomial.X (0 : Fin 1) ^ m) := by
  let u : ℝ → Poly 1 := fun s ↦ Real.exp ((m : ℝ) * s) • (MvPolynomial.X (0 : Fin 1) ^ m)
  have hu : IsEvolutionSolution eulerDeriv1 (MvPolynomial.X (0 : Fin 1) ^ m) u := by
    rw [isEvolutionSolution_def]
    refine ⟨by simp [u], fun α s _ ↦ ?_, fun α s ↦ ?_⟩
    · have heq : (fun r ↦ (u r).coeff α) =
          fun r ↦ NormedSpace.exp ((m : ℝ) * r) *
            (MvPolynomial.X (0 : Fin 1) ^ m : Poly 1).coeff α :=
        funext fun r ↦ by simp [u, smul_eq_mul, Real.exp_eq_exp_ℝ]
      rw [heq]
      exact ((NormedSpace.exp_analytic (𝕂 := ℝ) ((m : ℝ) * s)).comp
        ((analyticAt_const (v := (m : ℝ))).mul analyticAt_id)).mul analyticAt_const
    · have heq : (fun r ↦ (u r).coeff α) =
          fun r ↦ Real.exp ((m : ℝ) * r) * (MvPolynomial.X (0 : Fin 1) ^ m : Poly 1).coeff α :=
        funext fun r ↦ by simp [u, smul_eq_mul]
      rw [heq]
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp ((m : ℝ) * r))
          (Real.exp ((m : ℝ) * s) * (m : ℝ)) s := by
        simpa using ((hasDerivAt_id s).const_mul (m : ℝ)).exp
      refine (hd1.mul_const ((MvPolynomial.X (0 : Fin 1) ^ m : Poly 1).coeff α)).congr_deriv ?_
      rw [show u s = Real.exp ((m : ℝ) * s) • (MvPolynomial.X (0 : Fin 1) ^ m) from rfl,
        map_smul, eulerDeriv1_X_pow, smul_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  exact (eq_fdExp_of_isEvolutionSolution eulerDeriv1_mem_fdSet hu t).symm

/-- **Examples 132 (d)** dilation formula:
$(e^{t x\partial_x} p)(x) = p(e^t x)$ for all $t \in \mathbb{R}$, $x \in \mathbb{R}$, and
$p \in \mathbb{R}[x]$. -/
theorem eval_fdExp_eulerDeriv1 (t : ℝ) (x : Fin 1 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval x (fdExp eulerDeriv1 eulerDeriv1_mem_fdSet t p) =
      MvPolynomial.eval (fun _ ↦ Real.exp t * x 0) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    have hmon : MvPolynomial.monomial α c = c • (MvPolynomial.X (0 : Fin 1) ^ α 0) := by
      rw [X_pow_eq_monomial_single, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        ← fin1_eq_single α]
    rw [hmon, map_smul, fdExp_eulerDeriv1_X_pow, smul_smul, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul]
    simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, mul_pow,
      ← Real.exp_nat_mul]
    ring
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]

/-- **Examples 132 (d)**: $x \partial_x \in \mathfrak{d}_+$. -/
theorem eulerDeriv1_mem_posGeneratorSet : eulerDeriv1 ∈ posGeneratorSet 1 :=
  ⟨eulerDeriv1_mem_fdSet, fun t _ p hp x _ ↦ by
    rw [eval_fdExp_eulerDeriv1]; exact hp _ trivial⟩

/-- **Examples 132 (d)**: $-x \partial_x \in \mathfrak{d}_+$. -/
theorem neg_eulerDeriv1_mem_posGeneratorSet : -eulerDeriv1 ∈ posGeneratorSet 1 :=
  ⟨neg_mem_fdSet eulerDeriv1_mem_fdSet, fun t _ p hp x _ ↦ by
    rw [fdExp_neg_gen eulerDeriv1_mem_fdSet, eval_fdExp_eulerDeriv1]; exact hp _ trivial⟩

/-- **Examples 132 (d)** explicit resolvent on `mvPolyDegreeLE 1 d`:
whenever $1 - \lambda m \ne 0$ for all $m \le d$ (in particular, for all $\lambda \in \mathbb{R}$
when $d = 0$, and for all $\lambda < d^{-1}$ when $d \ge 1$),
$\mathrm{id} - \lambda (x\partial_x)|_{\mathbb{R}[x]_{\le d}}$ is invertible and satisfies
$(\mathrm{id} - \lambda x\partial_x)^{-1} x^m = (1 - \lambda m)^{-1} x^m$ for all $m \le d$. -/
theorem eulerDeriv1_resolvent_X_pow (d : ℕ) {lam : ℝ}
    (hlam : ∀ m : ℕ, m ≤ d → 1 - lam * (m : ℝ) ≠ 0) :
    ∃ u : (Module.End ℝ (mvPolyDegreeLE 1 d))ˣ,
      (u : Module.End ℝ (mvPolyDegreeLE 1 d)) =
        1 - lam • eulerDeriv1.restrict (eulerDeriv1_invariant_mvPolyDegreeLE d) ∧
      ∀ (m : ℕ) (hm : m ≤ d),
        (u.inv ⟨MvPolynomial.X (0 : Fin 1) ^ m,
          mem_mvPolyDegreeLE_iff.mpr ((totalDegree_X_pow_le m).trans hm)⟩).1 =
          (1 - lam * (m : ℝ))⁻¹ • (MvPolynomial.X (0 : Fin 1) ^ m) := by
  let L_inv_full : PolyEnd 1 :=
    (MvPolynomial.basisMonomials (Fin 1) ℝ).constr ℝ fun α ↦
      (1 - lam * (α 0 : ℝ))⁻¹ • MvPolynomial.monomial α (1 : ℝ)
  have hL_mon : ∀ α : Fin 1 →₀ ℕ,
      L_inv_full (MvPolynomial.monomial α 1) =
        (1 - lam * (α 0 : ℝ))⁻¹ • MvPolynomial.monomial α (1 : ℝ) := fun α ↦ by
    simpa [L_inv_full, MvPolynomial.coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 1) ℝ).constr_basis ℝ
        (fun α : Fin 1 →₀ ℕ ↦ (1 - lam * (α 0 : ℝ))⁻¹ • MvPolynomial.monomial α (1 : ℝ)) α
  have hL_inv : ∀ p ∈ mvPolyDegreeLE 1 d, L_inv_full p ∈ mvPolyDegreeLE 1 d := by
    intro p hp
    rw [poly_eq_sum_support p, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [map_smul, hL_mon]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_mvPolyDegreeLE_iff.mpr ?_))
    exact (MvPolynomial.totalDegree_monomial_le α 1).trans
      ((MvPolynomial.le_totalDegree hα).trans (mem_mvPolyDegreeLE_iff.mp hp))
  let A_d : Module.End ℝ (mvPolyDegreeLE 1 d) :=
    1 - lam • eulerDeriv1.restrict (eulerDeriv1_invariant_mvPolyDegreeLE d)
  let B_d : Module.End ℝ (mvPolyDegreeLE 1 d) := L_inv_full.restrict hL_inv
  have hAB : A_d * B_d = 1 := by
    refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
    change L_inv_full p - lam • eulerDeriv1 (L_inv_full p) = p
    conv_lhs => rw [poly_eq_sum_support p, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    conv_rhs => rw [poly_eq_sum_support p]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαd : α 0 ≤ d := by
      have h1 := (MvPolynomial.le_totalDegree hα).trans (mem_mvPolyDegreeLE_iff.mp hp)
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at h1
    rw [map_smul, hL_mon, map_smul, map_smul, fin1_eq_single α, eulerDeriv1_monomial_one]
    simp only [Finsupp.single_eq_same, smul_smul, ← sub_smul]
    congr 1
    have hne := hlam (α 0) hαd
    field_simp [hne]
  have hBA : B_d * A_d = 1 := by
    refine LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_
    change L_inv_full (p - lam • eulerDeriv1 p) = p
    conv_lhs => rw [poly_eq_sum_support p, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      map_sum]
    conv_rhs => rw [poly_eq_sum_support p]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαd : α 0 ≤ d := by
      have h1 := (MvPolynomial.le_totalDegree hα).trans (mem_mvPolyDegreeLE_iff.mp hp)
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at h1
    rw [map_sub, map_smul, map_smul, map_smul, fin1_eq_single α, eulerDeriv1_monomial_one,
      map_smul, hL_mon, map_smul, hL_mon]
    simp only [Finsupp.single_eq_same, smul_smul, ← sub_smul]
    congr 1
    have hne := hlam (α 0) hαd
    field_simp [hne]
  refine ⟨⟨A_d, B_d, hAB, hBA⟩, rfl, fun m _ ↦ ?_⟩
  change L_inv_full (MvPolynomial.X (0 : Fin 1) ^ m) = _
  rw [X_pow_eq_monomial_single, hL_mon]; simp

/-- **Remark 6.4 (c)** (singularity at $\lambda = d^{-1}$): for every $d \ge 1$, the operator
$\mathrm{id} - d^{-1} (x\partial_x)|_{\mathbb{R}[x]_{\le d}}$ annihilates $x^d \ne 0$ and is
therefore not invertible. -/
theorem eulerDeriv1_not_isUnit_at_inv_deg {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsUnit (1 - (d : ℝ)⁻¹ •
      eulerDeriv1.restrict (eulerDeriv1_invariant_mvPolyDegreeLE d)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hmem : (MvPolynomial.X (0 : Fin 1) ^ d : Poly 1) ∈ mvPolyDegreeLE 1 d :=
    mem_mvPolyDegreeLE_iff.mpr (totalDegree_X_pow_le d)
  intro ⟨u, hu⟩
  have hann : (u : Module.End ℝ (mvPolyDegreeLE 1 d)) ⟨MvPolynomial.X 0 ^ d, hmem⟩ = 0 := by
    rw [hu]; apply Subtype.ext
    change MvPolynomial.X (0 : Fin 1) ^ d - (d : ℝ)⁻¹ • eulerDeriv1 (MvPolynomial.X 0 ^ d) = 0
    rw [eulerDeriv1_X_pow, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul, sub_self]
  have hzero : (⟨MvPolynomial.X (0 : Fin 1) ^ d, hmem⟩ : mvPolyDegreeLE 1 d) = 0 := by
    have h := congrArg (fun L : Module.End ℝ (mvPolyDegreeLE 1 d) ↦
      L ⟨MvPolynomial.X 0 ^ d, hmem⟩) u.inv_val
    rw [mul_apply_eq_comp, hann, map_zero, one_apply_eq_self] at h
    exact h.symm
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℝ))) (congrArg Subtype.val hzero)
  simp at hev

/-- **Remark 6.4 (c)** (shrinking resolvent intervals $\varepsilon_d \to 0$): for any sequence
$(\varepsilon_d)_{d \in \mathbb{N}}$ of positive resolvent bounds for $x\partial_x$ on
$\mathbb{R}[x]_{\le d}$, one has $\varepsilon_d \le d^{-1}$ for all $d \ge 1$ and hence
$\lim_{d \to \infty} \varepsilon_d = 0$. -/
theorem eulerDeriv1_tendsto_eps_zero {ε : ℕ → ℝ}
    (hε_pos : ∀ d : ℕ, 0 < ε d)
    (hε_unit : ∀ d : ℕ, ∀ lam : ℝ, 0 ≤ lam → lam < ε d →
      IsUnit (1 - lam • eulerDeriv1.restrict (eulerDeriv1_invariant_mvPolyDegreeLE d))) :
    (∀ d : ℕ, 1 ≤ d → ε d ≤ (d : ℝ)⁻¹) ∧ Tendsto ε atTop (𝓝 0) := by
  have hle : ∀ d : ℕ, 1 ≤ d → ε d ≤ (d : ℝ)⁻¹ := fun d hd ↦ by
    by_contra hlt
    push Not at hlt
    exact eulerDeriv1_not_isUnit_at_inv_deg hd
      (hε_unit d (d : ℝ)⁻¹ (inv_nonneg.mpr (Nat.cast_nonneg d)) hlt)
  refine ⟨hle, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun d ↦ (hε_pos d).le)
    (by filter_upwards [eventually_ge_atTop 1] with d hd; exact hle d hd)⟩

end ExamplesAndRemark

end Papers.arxiv_2602_10926

end
