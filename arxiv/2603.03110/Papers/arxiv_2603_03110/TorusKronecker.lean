module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne M Lawton, "Joint distribution of
   leftmost digits in positional notation and Schanuels's conjecture", arXiv:2603.03110 (v2),
   https://arxiv.org/abs/2603.03110v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.ComfortRoss
public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Continuous
import TauCeti.Topology.Circle.AddCircle

/-!
# Kronecker's Density Theorem on the Standard Torus $\mathbb{T}^n$

This module formalizes the one-parameter flow $\varphi_\omega : \mathbb{R} \to \mathbb{T}^n$ on
the standard torus `UnitAddTorus (Fin n)` and proves Kronecker's theorem (`\label{lem2}` in
Wayne M. Lawton, *Joint distribution of leftmost digits in positional notation and Schanuels's
conjecture*, `arXiv:2603.03110v2`): the image of $\varphi_\omega$ is dense in $\mathbb{T}^n$ if
and only if $\omega_1, \dots, \omega_n$ are linearly independent over $\mathbb{Q}$.

## Main declarations

- `Papers.arxiv_2603_03110.torusLineHom`: the continuous additive homomorphism
  $\varphi_\omega : \mathbb{R} \to+ \mathrm{UnitAddTorus}\ (\mathrm{Fin}\ n)$ given by
  $\varphi_\omega(t) = (t \omega_1 + \mathbb{Z}, \dots, t \omega_n + \mathbb{Z})$.
- `Papers.arxiv_2603_03110.denseRange_torusLineHom_iff`: Kronecker's density criterion
  $\mathrm{DenseRange}\ \varphi_\omega \iff \mathrm{LinearIndependent}\ \mathbb{Q}\ \omega$.
- `Papers.arxiv_2603_03110.denseRange_torusLineHom_comp_log`: density of
  $x \mapsto \varphi_\omega(\ln x)$ on $\mathbb{R}_+$ when $\omega$ is $\mathbb{Q}$-linearly
  independent.

## Source correspondence

- `integers.tex`:
  `torusLineHom`, `denseRange_torusLineHom_iff`, `denseRange_torusLineHom_comp_log`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03110

open AddCircle Filter Function Set Topology

/-- The one-parameter additive homomorphism $\varphi_\omega : \mathbb{R} \to+ \mathbb{T}^n$
sending $t \in \mathbb{R}$ to $(t \omega_1 \bmod 1, \dots, t \omega_n \bmod 1)$ in
`UnitAddTorus (Fin n)`. -/
noncomputable def torusLineHom {n : ℕ} (ω : Fin n → ℝ) : ℝ →+ UnitAddTorus (Fin n) where
  toFun t i := ((t * ω i : ℝ) : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' t s := by ext i; simp [add_mul]

/-- Definitional characterization of `torusLineHom`. -/
lemma torusLineHom_def {n : ℕ} (ω : Fin n → ℝ) :
    ⇑(torusLineHom ω) = fun t i ↦ ((t * ω i : ℝ) : UnitAddCircle) :=
  rfl

/-- Coordinatewise evaluation of `torusLineHom`. -/
@[simp, grind =]
lemma torusLineHom_apply {n : ℕ} (ω : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    torusLineHom ω t i = ((t * ω i : ℝ) : UnitAddCircle) :=
  rfl

/-- Continuity of `torusLineHom ω`. -/
theorem continuous_torusLineHom {n : ℕ} (ω : Fin n → ℝ) : Continuous (torusLineHom ω) :=
  continuous_pi fun _ ↦
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)

private def torusToPiCircleMulEquiv (n : ℕ) :
    Multiplicative (UnitAddTorus (Fin n)) ≃ₜ* (Fin n → Multiplicative UnitAddCircle) where
  toFun x i := Multiplicative.ofAdd (Multiplicative.toAdd x i)
  invFun y := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (y i))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦
    continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp (continuous_pi fun i ↦
    continuous_toAdd.comp (continuous_apply i))

private lemma dual_character_decomposition {n : ℕ}
    (χ : PontryaginDual (Multiplicative (UnitAddTorus (Fin n)))) :
    ∃ m : Fin n → ℤ, ∀ x : UnitAddTorus (Fin n),
      χ (Multiplicative.ofAdd x) = ∏ i : Fin n, AddCircle.toCircle (m i • x i) := by
  let e1 := PontryaginDual.congr (torusToPiCircleMulEquiv n)
  let e2 := PontryaginDual.piMulEquiv (fun _ : Fin n ↦ Multiplicative UnitAddCircle)
  let ψ : ∀ i : Fin n, PontryaginDual (Multiplicative UnitAddCircle) := e2 (e1 χ)
  let m : Fin n → ℤ := fun i ↦
    Multiplicative.toAdd ((TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).symm (ψ i))
  refine ⟨m, fun x ↦ ?_⟩
  have hχ : χ = e1.symm (e2.symm ψ) := by
    dsimp only [ψ]
    rw [e2.symm_apply_apply, e1.symm_apply_apply]
  rw [hχ]
  simp only [e1, e2, PontryaginDual.congr_symm_apply, PontryaginDual.piMulEquiv_symm_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hψi : ψ i = TauCeti.fourierPontryaginDual (T := (1 : ℝ)) (m i) :=
    (TauCeti.fourierPontryaginDualEquiv_apply_symm_apply (ψ i)).symm
  rw [hψi]
  ext1
  rw [TauCeti.coe_fourierPontryaginDual, fourier_apply]
  rfl

private lemma toCircle_linear_eq_one_imp_zero {α : ℝ}
    (h : ∀ t : ℝ, AddCircle.toCircle ((t * α : ℝ) : UnitAddCircle) = 1) : α = 0 := by
  by_contra hα
  have hzero : ∀ t : ℝ, ((t * α : ℝ) : UnitAddCircle) = 0 := fun t ↦
    AddCircle.injective_toCircle one_ne_zero ((h t).trans AddCircle.toCircle_zero.symm)
  have hhalf := hzero ((2 * α)⁻¹)
  have hsimp : ((2 * α)⁻¹ * α : ℝ) = (1 / 2 : ℝ) := by
    field_simp
  rw [hsimp] at hhalf
  exact AddCircle.coe_half_period_ne_zero one_ne_zero hhalf

/-- **Lemma 2 (`\label{lem2}`, Kronecker's density theorem)**: the image of the one-parameter
subgroup $\varphi_\omega : \mathbb{R} \to \mathbb{T}^n$ is dense in $\mathbb{T}^n$ if and only if
$\omega_1, \dots, \omega_n$ are linearly independent over $\mathbb{Q}$. -/
theorem denseRange_torusLineHom_iff {n : ℕ} (ω : Fin n → ℝ) :
    DenseRange (torusLineHom ω) ↔ LinearIndependent ℚ ω := by
  constructor
  · intro hdense
    rw [Fintype.linearIndependent_iff]
    intro q hq
    obtain ⟨N, hN_pos, hN_int⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i : Fin n, ∃ m : ℤ, (N : ℚ) * q i = m := by
      refine ⟨∏ i : Fin n, (q i).den, Finset.prod_pos fun i _ ↦ (q i).den_pos, fun i ↦ ?_⟩
      have hdvd : (q i).den ∣ ∏ j : Fin n, (q j).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(q i).num * (k : ℤ), ?_⟩
      have hq_eq : ((q i).den : ℚ) * q i = ((q i).num : ℚ) := Rat.den_mul_eq_num (q i)
      calc ((∏ j : Fin n, (q j).den : ℕ) : ℚ) * q i
          = (k : ℚ) * (((q i).den : ℚ) * q i) := by rw [hk]; push_cast; ring
        _ = (k : ℚ) * ((q i).num : ℚ) := by rw [hq_eq]
        _ = (((q i).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
    choose m hm using hN_int
    have hm_sum : ∑ i : Fin n, (m i : ℝ) * ω i = 0 := by
      have hq_real : ∑ i : Fin n, (q i : ℝ) * ω i = 0 := by
        simpa [Rat.smul_def] using hq
      have hq' : (N : ℝ) * ∑ i : Fin n, (q i : ℝ) * ω i = 0 := by rw [hq_real, mul_zero]
      rw [Finset.mul_sum] at hq'
      have hterm : ∀ i : Fin n, (N : ℝ) * ((q i : ℝ) * ω i) = (m i : ℝ) * ω i := by
        intro i
        have hmi : (N : ℝ) * (q i : ℝ) = (m i : ℝ) := by exact_mod_cast hm i
        calc (N : ℝ) * ((q i : ℝ) * ω i) = ((N : ℝ) * (q i : ℝ)) * ω i := by ring
          _ = (m i : ℝ) * ω i := by rw [hmi]
      simpa only [hterm] using hq'
    let f : UnitAddTorus (Fin n) → Circle := fun x ↦ ∏ i : Fin n, AddCircle.toCircle (m i • x i)
    have hf_cont : Continuous f := by
      classical
      suffices ∀ s : Finset (Fin n),
          Continuous fun x : UnitAddTorus (Fin n) ↦ ∏ i ∈ s, AddCircle.toCircle (m i • x i) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (AddCircle.continuous_toCircle.comp
          ((continuous_zsmul (m i)).comp (continuous_apply i))).mul ih
    have hf_range : ∀ t : ℝ, f (torusLineHom ω t) = 1 := by
      intro t
      dsimp only [f]
      have hprod : ∀ (s : Finset (Fin n)),
          ∏ i ∈ s, AddCircle.toCircle (m i • torusLineHom ω t i) =
            AddCircle.toCircle (((t * ∑ i ∈ s, (m i : ℝ) * ω i : ℝ)) : UnitAddCircle) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← AddCircle.toCircle_add]
          congr 1
          rw [torusLineHom_apply, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
          congr 1
          ring
      rw [hprod, hm_sum, mul_zero, AddCircle.coe_zero, AddCircle.toCircle_zero]
    have hf_all : ∀ x : UnitAddTorus (Fin n), f x = 1 := by
      intro x
      exact (isClosed_eq hf_cont continuous_const).closure_subset_iff.mpr
        (by rintro _ ⟨t, rfl⟩; exact hf_range t) (hdense x)
    intro i
    have hm_i_zero : m i = 0 := by
      by_contra hmi
      have hci : ∀ u : UnitAddCircle, AddCircle.toCircle (m i • u) = 1 := by
        intro u
        classical
        have h := hf_all (Pi.single i u)
        dsimp only [f] at h
        rw [Finset.prod_eq_single i] at h
        · simpa using h
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro hi_mem
          exact (hi_mem (Finset.mem_univ i)).elim
      have hchar_eq : TauCeti.fourierPontryaginDual (T := (1 : ℝ)) (m i) =
          TauCeti.fourierPontryaginDual (T := (1 : ℝ)) 0 := by
        ext u
        rw [TauCeti.coe_fourierPontryaginDual, TauCeti.coe_fourierPontryaginDual,
          fourier_apply, fourier_apply]
        simpa using congrArg Subtype.val (hci (Multiplicative.toAdd u))
      exact hmi (TauCeti.fourierPontryaginDual_injective one_ne_zero hchar_eq)
    have hNq : (N : ℚ) * q i = 0 := by
      rw [hm i, hm_i_zero, Int.cast_zero]
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    exact (mul_eq_zero.mp hNq).resolve_left hN_ne
  · intro hli
    rw [denseRange_iff_closure_range]
    by_contra hnot_univ
    let H : AddSubgroup (UnitAddTorus (Fin n)) :=
      (AddMonoidHom.range (torusLineHom ω)).topologicalClosure
    have hH_closed : IsClosed (H : Set (UnitAddTorus (Fin n))) :=
      (AddMonoidHom.range (torusLineHom ω)).isClosed_topologicalClosure
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : UnitAddTorus (Fin n), x₀ ∉ H := by
      by_contra hall
      push Not at hall
      apply hnot_univ
      ext x
      simp only [Set.mem_univ, iff_true]
      exact hall x
    let K := Multiplicative (UnitAddTorus (Fin n) ⧸ H)
    have : T1Space (UnitAddTorus (Fin n) ⧸ H) :=
      QuotientAddGroup.t1Space_iff.mpr hH_closed
    have : CompactSpace K := inferInstanceAs (CompactSpace (UnitAddTorus (Fin n) ⧸ H))
    have : T1Space K := inferInstanceAs (T1Space (UnitAddTorus (Fin n) ⧸ H))
    let qHom : Multiplicative (UnitAddTorus (Fin n)) →ₜ* K :=
      { toFun := fun x ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd x))
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_ofAdd.comp
          (QuotientAddGroup.continuous_mk.comp continuous_toAdd) }
    have hqx₀_ne : qHom (Multiplicative.ofAdd x₀) ≠ 1 := by
      intro h1
      have hmk : (QuotientAddGroup.mk x₀ : UnitAddTorus (Fin n) ⧸ H) = 0 :=
        Multiplicative.ofAdd.injective h1
      exact hx₀ ((QuotientAddGroup.eq_zero_iff x₀).mp hmk)
    obtain ⟨χ₀, hχ₀⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace hqx₀_ne
    let χ : PontryaginDual (Multiplicative (UnitAddTorus (Fin n))) := χ₀.comp qHom
    have hχ_H : ∀ y ∈ H, χ (Multiplicative.ofAdd y) = 1 := by
      intro y hy
      have hqy : qHom (Multiplicative.ofAdd y) = 1 := by
        change Multiplicative.ofAdd (QuotientAddGroup.mk y : UnitAddTorus (Fin n) ⧸ H) = 1
        rw [(QuotientAddGroup.eq_zero_iff y).mpr hy]
        rfl
      change χ₀ (qHom (Multiplicative.ofAdd y)) = 1
      rw [hqy, _root_.map_one]
    have hχ_x₀ : χ (Multiplicative.ofAdd x₀) ≠ 1 := by
      change χ₀ (qHom (Multiplicative.ofAdd x₀)) ≠ 1
      rw [← _root_.map_one χ₀]
      exact hχ₀
    obtain ⟨m, hm⟩ := dual_character_decomposition χ
    have hm_nontriv : ∃ i : Fin n, m i ≠ 0 := by
      by_contra hall0
      push Not at hall0
      apply hχ_x₀
      rw [hm x₀]
      simp [hall0]
    have hlin_zero : ∑ i : Fin n, (m i : ℝ) * ω i = 0 := by
      apply toCircle_linear_eq_one_imp_zero
      intro t
      have ht_mem : torusLineHom ω t ∈ H :=
        subset_closure ⟨t, rfl⟩
      have h1 := hχ_H (torusLineHom ω t) ht_mem
      rw [hm (torusLineHom ω t)] at h1
      have hprod : ∀ s : Finset (Fin n),
          ∏ i ∈ s, AddCircle.toCircle (m i • torusLineHom ω t i) =
            AddCircle.toCircle (((t * ∑ i ∈ s, (m i : ℝ) * ω i : ℝ)) : UnitAddCircle) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← AddCircle.toCircle_add]
          congr 1
          rw [torusLineHom_apply, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
          congr 1
          ring
      rw [hprod] at h1
      exact h1
    have hq_rel : ∑ i : Fin n, (m i : ℚ) • ω i = 0 := by
      simpa [Rat.smul_def] using hlin_zero
    rcases hm_nontriv with ⟨i₀, hi₀⟩
    have hmi₀_q : (m i₀ : ℚ) = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i ↦ (m i : ℚ)) hq_rel i₀
    exact hi₀ (Int.cast_eq_zero.mp hmi₀_q)

/-- If $\omega_1, \dots, \omega_n$ are $\mathbb{Q}$-linearly independent, then the map
$x \mapsto \varphi_\omega(\ln x)$ from $\mathbb{R}_+$ to $\mathbb{T}^n$ has dense range. -/
theorem denseRange_torusLineHom_comp_log {n : ℕ} {ω : Fin n → ℝ}
    (hω : LinearIndependent ℚ ω) :
    DenseRange (fun x : Set.Ioi (0 : ℝ) ↦ torusLineHom ω (Real.log x.1)) :=
  ((denseRange_torusLineHom_iff ω).mpr hω).comp
    (Function.Surjective.denseRange fun y ↦ ⟨⟨Real.exp y, Real.exp_pos y⟩, Real.log_exp y⟩)
    (continuous_torusLineHom ω)

end Papers.arxiv_2603_03110
