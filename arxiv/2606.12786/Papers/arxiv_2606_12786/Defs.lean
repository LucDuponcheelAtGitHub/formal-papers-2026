module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexInterval
public import TauCeti.Analysis.InnerProductSpace.Coercive

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Physical Parameters, Gradient Sobolev Spaces, and Complex Lax–Milgram

This module defines the standing physical parameters, gradient-normed 1D complex Sobolev Hilbert
spaces, and the complex Lax–Milgram theorem for the thermoelastic suspension bridge model coupled
with Cattaneo heat conduction (`arXiv:2606.12786`, Sections 1–2):

1. **Physical parameters (`BridgeParameters`)**: positive physical constants
   `L, ρ, ρ₁, ρ₂, ρ₃, α, κ, b, τ, σ, β, γ > 0` and nonzero thermo-mechanical coupling `m ≠ 0`,
   wave-speed equality `equalWaveSpeeds`, stability coefficients `chi0` and `chi1`, algebraic
   identity `chi0_add_chi1_mul` proving `¬ (chi0 = 0 ∧ chi1 = 0)`, and concrete parameter
   witnesses across all dynamic regimes.
2. **Gradient-normed 1D complex Sobolev Hilbert spaces (`H1ZeroGrad`, `H1ZeroMeanGrad`)**:
   the Dirichlet space $H_0^1(0, L; \mathbb{C})$ and zero-mean space $H_*^1(0, L; \mathbb{C})$
   equipped with the derivative inner product $\langle u_x, v_x \rangle_{L^2}$, Poincaré /
   Poincaré–Wirtinger inequalities, equivalence with ambient $W^{1,2}(0, L; \mathbb{C})$, and
   Hilbert completeness.
3. **Complex Lax–Milgram theorem (`existsUnique_of_coercive_sesquilinear`)**: unique solvability
   and a priori norm bound for coercive bounded sesquilinear forms on complex Hilbert spaces.

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  Section 1 (standing parameter assumptions, `eq. (1)`, L54–106) and Section 2
  (function spaces $L^2, L_*^2, H^1, H_0^1, H_*^1$, Poincaré inequality, and Lax–Milgram
  reduction in `Lemma 2.6`, L269–456).

## Formalization notes

The algebraic identity `not_chi0_eq_zero_and_chi1_eq_zero` shows that Case 3 `χ₀ = 0 ∧ χ₁ = 0`
in `Theorem 2.3` cannot occur under the standing assumptions,
leaving the theorem statement vacuously valid on that disjunct.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

/-! ### 1. Standing Physical Parameters -/

section Parameters

/-- Standing physical parameters of the thermoelastic suspension bridge model with Cattaneo heat
conduction on the spatial interval `(0, L)`. -/
structure BridgeParameters where
  /-- Length `L > 0` of the bridge span `(0, L)`. -/
  L : ℝ
  /-- Density `ρ > 0` of the main cable. -/
  ρ : ℝ
  /-- Linear mass density `ρ₁ > 0` of the bridge deck beam. -/
  ρ₁ : ℝ
  /-- Rotational moment of inertia `ρ₂ > 0` of the bridge deck cross-section. -/
  ρ₂ : ℝ
  /-- Thermal inertia `ρ₃ > 0` of the Cattaneo heat subsystem. -/
  ρ₃ : ℝ
  /-- Elastic modulus `α > 0` of the main cable. -/
  α : ℝ
  /-- Shear stiffness `κ > 0` of the bridge deck beam. -/
  κ : ℝ
  /-- Bending stiffness `b > 0` of the bridge deck beam. -/
  b : ℝ
  /-- Cattaneo thermal relaxation time `τ > 0`. -/
  τ : ℝ
  /-- Thermal conductivity parameter `σ > 0`. -/
  σ : ℝ
  /-- Elastic stiffness `β > 0` of the vertical suspenders. -/
  β : ℝ
  /-- Internal frictional damping `γ > 0` of the main cable. -/
  γ : ℝ
  /-- Nonzero thermo-mechanical coupling coefficient `m ≠ 0`. -/
  m : ℝ
  /-- Positivity of the span length `L`. -/
  hL : 0 < L
  /-- Positivity of the main-cable density `ρ`. -/
  hρ : 0 < ρ
  /-- Positivity of the deck linear density `ρ₁`. -/
  hρ₁ : 0 < ρ₁
  /-- Positivity of the deck rotational inertia `ρ₂`. -/
  hρ₂ : 0 < ρ₂
  /-- Positivity of the thermal inertia `ρ₃`. -/
  hρ₃ : 0 < ρ₃
  /-- Positivity of the cable elastic modulus `α`. -/
  hα : 0 < α
  /-- Positivity of the deck shear stiffness `κ`. -/
  hκ : 0 < κ
  /-- Positivity of the deck bending stiffness `b`. -/
  hb : 0 < b
  /-- Positivity of the Cattaneo relaxation time `τ`. -/
  hτ : 0 < τ
  /-- Positivity of the thermal conductivity `σ`. -/
  hσ : 0 < σ
  /-- Positivity of the suspender stiffness `β`. -/
  hβ : 0 < β
  /-- Positivity of the main-cable damping `γ`. -/
  hγ : 0 < γ
  /-- Nonvanishing of the thermo-mechanical coupling `m`. -/
  hm : m ≠ 0

namespace BridgeParameters

/-- Equal wave-speed condition `ρ₁ / κ = ρ₂ / b` on the bridge deck. -/
def equalWaveSpeeds (p : BridgeParameters) : Prop := p.ρ₁ / p.κ = p.ρ₂ / p.b

theorem equalWaveSpeeds_def (p : BridgeParameters) :
    p.equalWaveSpeeds = (p.ρ₁ / p.κ = p.ρ₂ / p.b) := by rfl

@[simp, grind =]
theorem equalWaveSpeeds_iff (p : BridgeParameters) :
    p.equalWaveSpeeds ↔ p.ρ₁ / p.κ = p.ρ₂ / p.b := by rfl

/-- First parameter-dependent coefficient `χ₀` governing non-exponential stability. -/
def chi0 (p : BridgeParameters) : ℝ :=
  p.κ * (p.ρ₂ / p.b - p.ρ₁ / p.κ) * (p.ρ₃ - p.ρ₂ / (p.b * p.τ)) + p.m ^ 2 * p.ρ₂ / p.b

theorem chi0_def (p : BridgeParameters) :
    p.chi0 = p.κ * (p.ρ₂ / p.b - p.ρ₁ / p.κ) * (p.ρ₃ - p.ρ₂ / (p.b * p.τ)) +
      p.m ^ 2 * p.ρ₂ / p.b := by rfl

/-- Second parameter-dependent coefficient `χ₁` governing non-exponential stability. -/
def chi1 (p : BridgeParameters) : ℝ :=
  -p.m ^ 2 - p.κ * p.ρ₃ + p.κ * p.ρ₂ / (p.τ * p.b)

theorem chi1_def (p : BridgeParameters) :
    p.chi1 = -p.m ^ 2 - p.κ * p.ρ₃ + p.κ * p.ρ₂ / (p.τ * p.b) := by rfl

/-- Algebraic identity `χ₀ + χ₁ (ρ₂ / b - ρ₁ / κ) = m² ρ₁ / κ`. -/
theorem chi0_add_chi1_mul (p : BridgeParameters) :
    p.chi0 + p.chi1 * (p.ρ₂ / p.b - p.ρ₁ / p.κ) = p.m ^ 2 * p.ρ₁ / p.κ := by
  rw [chi0_def, chi1_def]
  have hκ : p.κ ≠ 0 := p.hκ.ne'
  have hb : p.b ≠ 0 := p.hb.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  field_simp
  ring

/-- Under the standing assumptions (`ρ₁, κ > 0`, `m ≠ 0`), `χ₀ = 0` and `χ₁ = 0` cannot hold
simultaneously. -/
theorem not_chi0_eq_zero_and_chi1_eq_zero (p : BridgeParameters) :
    ¬ (p.chi0 = 0 ∧ p.chi1 = 0) := by
  rintro ⟨h0, h1⟩
  have hid := p.chi0_add_chi1_mul
  rw [h0, h1, zero_mul, zero_add] at hid
  have hpos : 0 < p.m ^ 2 * p.ρ₁ / p.κ :=
    div_pos (mul_pos (sq_pos_of_ne_zero p.hm) p.hρ₁) p.hκ
  linarith

/-- Concrete equal-wave-speed parameter witness (`L = π`, all positive constants `1`, `χ₀ = 1`,
`χ₁ = -1`). -/
@[expose] def unitEqualSpeeds : BridgeParameters where
  L := Real.pi
  ρ := 1; ρ₁ := 1; ρ₂ := 1; ρ₃ := 1
  α := 1; κ := 1; b := 1; τ := 1; σ := 1; β := 1; γ := 1; m := 1
  hL := Real.pi_pos
  hρ := zero_lt_one; hρ₁ := zero_lt_one; hρ₂ := zero_lt_one; hρ₃ := zero_lt_one
  hα := zero_lt_one; hκ := zero_lt_one; hb := zero_lt_one; hτ := zero_lt_one
  hσ := zero_lt_one; hβ := zero_lt_one; hγ := zero_lt_one; hm := one_ne_zero

theorem unitEqualSpeeds_equalWaveSpeeds : unitEqualSpeeds.equalWaveSpeeds := by
  rw [equalWaveSpeeds_iff]; norm_num [unitEqualSpeeds]

theorem unitEqualSpeeds_chi0_ne_zero : unitEqualSpeeds.chi0 ≠ 0 := by
  rw [chi0_def]; norm_num [unitEqualSpeeds]

/-- Concrete unequal-wave-speed parameter witness with `χ₀ ≠ 0` and `χ₁ = 0`. -/
@[expose] def unequalChi0NeChi1Zero : BridgeParameters where
  L := Real.pi
  ρ := 1; ρ₁ := 1; ρ₂ := 3; ρ₃ := 2
  α := 1; κ := 1; b := 1; τ := 1; σ := 1; β := 1; γ := 1; m := 1
  hL := Real.pi_pos
  hρ := zero_lt_one; hρ₁ := zero_lt_one; hρ₂ := (by norm_num); hρ₃ := (by norm_num)
  hα := zero_lt_one; hκ := zero_lt_one; hb := zero_lt_one; hτ := zero_lt_one
  hσ := zero_lt_one; hβ := zero_lt_one; hγ := zero_lt_one; hm := one_ne_zero

theorem unequalChi0NeChi1Zero_not_equalWaveSpeeds :
    ¬ unequalChi0NeChi1Zero.equalWaveSpeeds := by
  rw [equalWaveSpeeds_iff]; norm_num [unequalChi0NeChi1Zero]

theorem unequalChi0NeChi1Zero_chi0_ne_zero : unequalChi0NeChi1Zero.chi0 ≠ 0 := by
  rw [chi0_def]; norm_num [unequalChi0NeChi1Zero]

theorem unequalChi0NeChi1Zero_chi1_eq_zero : unequalChi0NeChi1Zero.chi1 = 0 := by
  rw [chi1_def]; norm_num [unequalChi0NeChi1Zero]

/-- Concrete unequal-wave-speed parameter witness in the open regime `χ₀ = 0, χ₁ ≠ 0`. -/
@[expose] def unequalChi0ZeroChi1NeZero : BridgeParameters where
  L := Real.pi
  ρ := 1; ρ₁ := 1; ρ₂ := 2; ρ₃ := 2
  α := 1; κ := 1; b := 1; τ := 1 / 2; σ := 1; β := 1; γ := 1; m := 1
  hL := Real.pi_pos
  hρ := zero_lt_one; hρ₁ := zero_lt_one; hρ₂ := (by norm_num); hρ₃ := (by norm_num)
  hα := zero_lt_one; hκ := zero_lt_one; hb := zero_lt_one; hτ := (by norm_num)
  hσ := zero_lt_one; hβ := zero_lt_one; hγ := zero_lt_one; hm := one_ne_zero

theorem unequalChi0ZeroChi1NeZero_chi0_eq_zero : unequalChi0ZeroChi1NeZero.chi0 = 0 := by
  rw [chi0_def]; norm_num [unequalChi0ZeroChi1NeZero]

theorem unequalChi0ZeroChi1NeZero_chi1_ne_zero : unequalChi0ZeroChi1NeZero.chi1 ≠ 0 := by
  rw [chi1_def]; norm_num [unequalChi0ZeroChi1NeZero]

end BridgeParameters

end Parameters

/-! ### 2. Complex 1D Sobolev Spaces with Gradient Inner Products -/

section GradientSpaces

/-- Ambient `L²((0, L); ℂ)` space on the interval `(0, L)`. -/
abbrev L2Interval (L : ℝ) : Type _ := Lp ℂ 2 (volume.restrict (Ioo 0 L))

/-- Ambient `W^{1,2}((0, L); ℂ)` space on the open interval `(0, L)`. -/
abbrev H1Interval (L : ℝ) : Type _ := W12Complex volume (intervalOpen 0 L)

/-- The `W^{1,2}` squared norm on `(0, L)` decomposes as `‖value u‖² + ‖deriv u‖²`. -/
theorem w12_norm_sq_eq (L : ℝ) (u : H1Interval L) :
    ‖u‖ ^ 2 = ‖W12Complex.value u‖ ^ 2 + ‖W12Complex.deriv u‖ ^ 2 :=
  W12Complex.norm_sq_eq_value_add_deriv u

/-- The Dirichlet Sobolev space $H_0^1(0, L; \mathbb{C})$ endowed with the gradient inner product
$\langle u, v\rangle_{H_0^1} = \langle u_x, v_x\rangle_{L^2}$ and norm $\|u_x\|_{L^2}$. -/
@[ext]
structure H1ZeroGrad (L : ℝ) where
  /-- Underlying element of `TauCeti.w12ZeroSubmodule volume (intervalOpen 0 L)`. -/
  toW12 : w12ZeroSubmodule volume (intervalOpen 0 L)

namespace H1ZeroGrad

section Algebraic

variable {L : ℝ}

/-- Injectivity of the underlying inclusion `H1ZeroGrad.toW12`. -/
theorem toW12_injective : Function.Injective (toW12 (L := L)) := fun x y h ↦ by
  cases x; cases y; congr

end Algebraic
end H1ZeroGrad

/-- Scoped additive commutative group structure on `H1ZeroGrad L`. -/
scoped instance H1ZeroGrad.instAddCommGroup {L : ℝ} : AddCommGroup (H1ZeroGrad L) :=
  let zero : H1ZeroGrad L := ⟨0⟩
  let add (x y : H1ZeroGrad L) : H1ZeroGrad L := ⟨x.toW12 + y.toW12⟩
  let neg (x : H1ZeroGrad L) : H1ZeroGrad L := ⟨-x.toW12⟩
  let sub (x y : H1ZeroGrad L) : H1ZeroGrad L := ⟨x.toW12 - y.toW12⟩
  let nsmul (n : ℕ) (x : H1ZeroGrad L) : H1ZeroGrad L := ⟨n • x.toW12⟩
  let zsmul (n : ℤ) (x : H1ZeroGrad L) : H1ZeroGrad L := ⟨n • x.toW12⟩
  { add := add
    add_assoc := fun a b c ↦ H1ZeroGrad.ext (add_assoc a.toW12 b.toW12 c.toW12)
    zero := zero
    zero_add := fun a ↦ H1ZeroGrad.ext (zero_add a.toW12)
    add_zero := fun a ↦ H1ZeroGrad.ext (add_zero a.toW12)
    nsmul := nsmul
    nsmul_zero := fun a ↦ H1ZeroGrad.ext (zero_nsmul a.toW12)
    nsmul_succ := fun n a ↦ H1ZeroGrad.ext (succ_nsmul a.toW12 n)
    neg := neg
    sub := sub
    sub_eq_add_neg := fun a b ↦ H1ZeroGrad.ext (sub_eq_add_neg a.toW12 b.toW12)
    zsmul := zsmul
    zsmul_zero' := fun a ↦ H1ZeroGrad.ext (zero_zsmul a.toW12)
    zsmul_succ' := fun n a ↦ H1ZeroGrad.ext (SubNegMonoid.zsmul_succ' n a.toW12)
    zsmul_neg' := fun n a ↦ H1ZeroGrad.ext (SubNegMonoid.zsmul_neg' n a.toW12)
    neg_add_cancel := fun a ↦ H1ZeroGrad.ext (neg_add_cancel a.toW12)
    add_comm := fun a b ↦ H1ZeroGrad.ext (add_comm a.toW12 b.toW12) }

/-- Scoped complex vector space structure on `H1ZeroGrad L`. -/
scoped instance H1ZeroGrad.instModule {L : ℝ} : Module ℂ (H1ZeroGrad L) where
  smul c x := ⟨c • x.toW12⟩
  one_smul x := H1ZeroGrad.ext (one_smul ℂ x.toW12)
  mul_smul c d x := H1ZeroGrad.ext (mul_smul c d x.toW12)
  smul_zero c := H1ZeroGrad.ext (smul_zero c)
  smul_add c x y := H1ZeroGrad.ext (smul_add c x.toW12 y.toW12)
  add_smul c d x := H1ZeroGrad.ext (add_smul c d x.toW12)
  zero_smul x := H1ZeroGrad.ext (zero_smul ℂ x.toW12)

namespace H1ZeroGrad
section Algebraic
variable {L : ℝ}

@[simp] theorem toW12_zero : (0 : H1ZeroGrad L).toW12 = 0 := rfl
@[simp] theorem toW12_add (x y : H1ZeroGrad L) : (x + y).toW12 = x.toW12 + y.toW12 := rfl
@[simp] theorem toW12_neg (x : H1ZeroGrad L) : (-x).toW12 = -x.toW12 := rfl
@[simp] theorem toW12_sub (x y : H1ZeroGrad L) : (x - y).toW12 = x.toW12 - y.toW12 := rfl
@[simp] theorem toW12_smul (c : ℂ) (x : H1ZeroGrad L) : (c • x).toW12 = c • x.toW12 := rfl

/-- Value of `u : H1ZeroGrad L` in `L²(0, L; ℂ)`. -/
def val (u : H1ZeroGrad L) : L2Interval L := W12Complex.value u.toW12.1

/-- Weak derivative of `u : H1ZeroGrad L` in `L²(0, L; ℂ)`. -/
def deriv (u : H1ZeroGrad L) : L2Interval L := W12Complex.deriv u.toW12.1

theorem val_def (u : H1ZeroGrad L) : val u = W12Complex.value u.toW12.1 := by rfl
theorem deriv_def (u : H1ZeroGrad L) : deriv u = W12Complex.deriv u.toW12.1 := by rfl

@[simp] theorem val_zero : val (0 : H1ZeroGrad L) = 0 := by
  rw [val_def, toW12_zero, ZeroMemClass.coe_zero, ← W12Complex.valueL_apply, map_zero]
@[simp] theorem val_add (u v : H1ZeroGrad L) : val (u + v) = val u + val v := by
  simp [val_def, ← W12Complex.valueL_apply, map_add]
@[simp] theorem val_sub (u v : H1ZeroGrad L) : val (u - v) = val u - val v := by
  simp [val_def, ← W12Complex.valueL_apply, map_sub]
@[simp] theorem val_neg (u : H1ZeroGrad L) : val (-u) = -val u := by
  simp [val_def, ← W12Complex.valueL_apply, map_neg]
@[simp] theorem val_smul (c : ℂ) (u : H1ZeroGrad L) : val (c • u) = c • val u := by
  simp [val_def, ← W12Complex.valueL_apply, map_smul]

@[simp] theorem deriv_zero : deriv (0 : H1ZeroGrad L) = 0 := by simp [deriv_def]
@[simp] theorem deriv_add (u v : H1ZeroGrad L) : deriv (u + v) = deriv u + deriv v := by
  simp [deriv_def]
@[simp] theorem deriv_sub (u v : H1ZeroGrad L) : deriv (u - v) = deriv u - deriv v := by
  simp [deriv_def]
@[simp] theorem deriv_neg (u : H1ZeroGrad L) : deriv (-u) = -deriv u := by
  simp [deriv_def]
@[simp] theorem deriv_smul (c : ℂ) (u : H1ZeroGrad L) : deriv (c • u) = c • deriv u := by
  simp [deriv_def]

/-- Injectivity of `H1ZeroGrad.deriv` when `0 < L` (by Poincaré's inequality). -/
theorem deriv_injective {L : ℝ} (hL : 0 < L) : Function.Injective (deriv (L := L)) := by
  rw [Function.Injective]
  intro u v huv
  have hsub : deriv (u - v) = 0 := by rw [deriv_sub, huv, sub_self]
  have hpoinc :=
    W12Complex.norm_value_le_mul_norm_deriv_of_mem_w12ZeroSubmodule hL (u - v).toW12.2
  rw [show W12Complex.deriv (u - v).toW12.1 = deriv (u - v) from rfl, hsub, norm_zero,
    mul_zero] at hpoinc
  have hval0 : W12Complex.value (u - v).toW12.1 = 0 := norm_le_zero_iff.mp hpoinc
  have h0 : u - v = 0 := H1ZeroGrad.ext (Subtype.ext (W12Complex.ext_value (by
    simpa only [← W12Complex.valueL_apply, toW12_zero, ZeroMemClass.coe_zero, map_zero] using
      hval0)))
  exact sub_eq_zero.mp h0

end Algebraic

section InnerProduct

/-- Core inner-product data on `H1ZeroGrad L` from `0 < L`. -/
@[expose, instance_reducible]
def core {L : ℝ} (hL : 0 < L) : InnerProductSpace.Core ℂ (H1ZeroGrad L) where
  inner u v := ⟪deriv u, deriv v⟫_ℂ
  conj_inner_symm u v := inner_conj_symm _ _
  re_inner_nonneg u := inner_self_nonneg
  definite u hu := by
    have h0 : deriv u = 0 := inner_self_eq_zero.mp hu
    exact deriv_injective hL (h0.trans deriv_zero.symm)
  add_left u v w := by rw [deriv_add, inner_add_left]
  smul_left u v c := by rw [deriv_smul, inner_smul_left]

end InnerProduct
end H1ZeroGrad

/-- Normed additive commutative group structure on `H1ZeroGrad L` (from `Fact (0 < L)`). -/
scoped instance H1ZeroGrad.toNormedAddCommGroup (L : ℝ) [hL : Fact (0 < L)] :
    NormedAddCommGroup (H1ZeroGrad L) :=
  (H1ZeroGrad.core hL.out).toNormedAddCommGroup

/-- Complex inner product space structure on `H1ZeroGrad L` with gradient norm
`‖u‖ = ‖u_x‖_{L²}`. -/
scoped instance H1ZeroGrad.toInnerProductSpace (L : ℝ) [hL : Fact (0 < L)] :
    InnerProductSpace ℂ (H1ZeroGrad L) :=
  InnerProductSpace.ofCore (H1ZeroGrad.core hL.out).toCore

namespace H1ZeroGrad
section InnerProduct

theorem inner_eq {L : ℝ} [hL : Fact (0 < L)] (u v : H1ZeroGrad L) :
    ⟪u, v⟫_ℂ = ⟪deriv u, deriv v⟫_ℂ := by rfl

@[simp]
theorem norm_eq_norm_deriv {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroGrad L) :
    ‖u‖ = ‖deriv u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    inner_eq, norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Poincaré inequality on `H1ZeroGrad L`: `‖val u‖ ≤ L * ‖u‖`. -/
theorem norm_val_le {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroGrad L) :
    ‖val u‖ ≤ L * ‖u‖ := by
  rw [norm_eq_norm_deriv, val_def, deriv_def]
  simpa only [sub_zero] using
    W12Complex.norm_value_le_mul_norm_deriv_of_mem_w12ZeroSubmodule hL.out u.toW12.2

/-- Norm control from `W^{1,2}` to `H1ZeroGrad L`: `‖u‖ ≤ ‖u.toW12‖`. -/
theorem norm_le_norm_w12 {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroGrad L) :
    ‖u‖ ≤ ‖u.toW12‖ := by
  rw [norm_eq_norm_deriv, deriv_def]
  exact W12Complex.norm_deriv_le u.toW12.1

/-- Norm control from `H1ZeroGrad L` to `W^{1,2}`: `‖u.toW12‖ ≤ (L + 1) * ‖u‖`. -/
theorem norm_w12_le {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroGrad L) :
    ‖u.toW12‖ ≤ (L + 1) * ‖u‖ := by
  have hsq : ‖u.toW12‖ ^ 2 ≤ ((L + 1) * ‖u‖) ^ 2 := by
    change ‖u.toW12.1‖ ^ 2 ≤ _
    rw [W12Complex.norm_sq_eq_value_add_deriv]
    have hp := norm_val_le u
    rw [val_def, norm_eq_norm_deriv, deriv_def] at hp
    have hL0 : 0 ≤ L := hL.out.le
    have hval2 : ‖W12Complex.value u.toW12.1‖ ^ 2 ≤ (L * ‖W12Complex.deriv u.toW12.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [norm_eq_norm_deriv, deriv_def]
    nlinarith [sq_nonneg ‖W12Complex.deriv u.toW12.1‖, hL0]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith [hL.out]) (norm_nonneg _)) hsq

end InnerProduct
end H1ZeroGrad

scoped instance H1ZeroGrad.instCompleteSpace {L : ℝ} [hL : Fact (0 < L)] :
    CompleteSpace (H1ZeroGrad L) := by
  have hcomp : CompleteSpace (w12ZeroSubmodule volume (intervalOpen 0 L)) :=
    (w12ZeroSubmodule_isClosed (mu := volume) (Omega := intervalOpen 0 L)).completeSpace_coe
  have hL1 : 0 < L + 1 := by linarith [hL.out]
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hsW : CauchySeq (fun n ↦ (s n).toW12) := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs (ε / (L + 1)) (div_pos hε hL1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp_rw [dist_eq_norm] at hN ⊢
    calc ‖(s m).toW12 - (s n).toW12‖
        = ‖(s m - s n).toW12‖ := by rw [H1ZeroGrad.toW12_sub]
      _ ≤ (L + 1) * ‖s m - s n‖ := H1ZeroGrad.norm_w12_le (s m - s n)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hsW
  refine ⟨⟨w⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hw
  have h1 := H1ZeroGrad.norm_le_norm_w12 (s n - ⟨w⟩)
  rwa [H1ZeroGrad.toW12_sub] at h1

namespace H1ZeroGrad
section InnerProduct

/-- Continuous linear map `u ↦ u.val` from `H1ZeroGrad L` to `L²(0, L; ℂ)`. -/
def valCLM (L : ℝ) [hL : Fact (0 < L)] : H1ZeroGrad L →L[ℂ] L2Interval L :=
  LinearMap.mkContinuous
    { toFun := val
      map_add' := fun u v ↦ val_add u v
      map_smul' := fun c u ↦ by simp }
    L norm_val_le

@[simp] theorem valCLM_apply {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroGrad L) :
    valCLM L u = val u := by rfl

/-- Continuous linear map `u ↦ u.deriv` from `H1ZeroGrad L` to `L²(0, L; ℂ)`. -/
def derivCLM (L : ℝ) [hL : Fact (0 < L)] : H1ZeroGrad L →L[ℂ] L2Interval L :=
  LinearMap.mkContinuous
    { toFun := deriv
      map_add' := fun u v ↦ deriv_add u v
      map_smul' := fun c u ↦ by simp }
    1 (fun u ↦ by change ‖deriv u‖ ≤ 1 * ‖u‖; rw [one_mul, norm_eq_norm_deriv])

@[simp] theorem derivCLM_apply {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroGrad L) :
    derivCLM L u = deriv u := by rfl

end InnerProduct

end H1ZeroGrad

/-- The zero-mean Sobolev space $H_*^1(0, L; \mathbb{C})$ endowed with the gradient inner product
$\langle u, v\rangle_{H_*^1} = \langle u_x, v_x\rangle_{L^2}$ and norm $\|u_x\|_{L^2}$. -/
@[ext]
structure H1ZeroMeanGrad (L : ℝ) where
  /-- Underlying element of `MeasureTheory.zeroMeanW12Submodule 0 L`. -/
  toW12 : zeroMeanW12Submodule 0 L

namespace H1ZeroMeanGrad

section Algebraic

variable {L : ℝ}

/-- Injectivity of the underlying inclusion `H1ZeroMeanGrad.toW12`. -/
theorem toW12_injective : Function.Injective (toW12 (L := L)) := fun x y h ↦ by
  cases x; cases y; congr

end Algebraic
end H1ZeroMeanGrad

/-- Scoped additive commutative group structure on `H1ZeroMeanGrad L`. -/
scoped instance H1ZeroMeanGrad.instAddCommGroup {L : ℝ} : AddCommGroup (H1ZeroMeanGrad L) :=
  let zero : H1ZeroMeanGrad L := ⟨0⟩
  let add (x y : H1ZeroMeanGrad L) : H1ZeroMeanGrad L := ⟨x.toW12 + y.toW12⟩
  let neg (x : H1ZeroMeanGrad L) : H1ZeroMeanGrad L := ⟨-x.toW12⟩
  let sub (x y : H1ZeroMeanGrad L) : H1ZeroMeanGrad L := ⟨x.toW12 - y.toW12⟩
  let nsmul (n : ℕ) (x : H1ZeroMeanGrad L) : H1ZeroMeanGrad L := ⟨n • x.toW12⟩
  let zsmul (n : ℤ) (x : H1ZeroMeanGrad L) : H1ZeroMeanGrad L := ⟨n • x.toW12⟩
  { add := add
    add_assoc := fun a b c ↦ H1ZeroMeanGrad.ext (add_assoc a.toW12 b.toW12 c.toW12)
    zero := zero
    zero_add := fun a ↦ H1ZeroMeanGrad.ext (zero_add a.toW12)
    add_zero := fun a ↦ H1ZeroMeanGrad.ext (add_zero a.toW12)
    nsmul := nsmul
    nsmul_zero := fun a ↦ H1ZeroMeanGrad.ext (zero_nsmul a.toW12)
    nsmul_succ := fun n a ↦ H1ZeroMeanGrad.ext (succ_nsmul a.toW12 n)
    neg := neg
    sub := sub
    sub_eq_add_neg := fun a b ↦ H1ZeroMeanGrad.ext (sub_eq_add_neg a.toW12 b.toW12)
    zsmul := zsmul
    zsmul_zero' := fun a ↦ H1ZeroMeanGrad.ext (zero_zsmul a.toW12)
    zsmul_succ' := fun n a ↦ H1ZeroMeanGrad.ext (SubNegMonoid.zsmul_succ' n a.toW12)
    zsmul_neg' := fun n a ↦ H1ZeroMeanGrad.ext (SubNegMonoid.zsmul_neg' n a.toW12)
    neg_add_cancel := fun a ↦ H1ZeroMeanGrad.ext (neg_add_cancel a.toW12)
    add_comm := fun a b ↦ H1ZeroMeanGrad.ext (add_comm a.toW12 b.toW12) }

/-- Scoped complex vector space structure on `H1ZeroMeanGrad L`. -/
scoped instance H1ZeroMeanGrad.instModule {L : ℝ} : Module ℂ (H1ZeroMeanGrad L) where
  smul c x := ⟨c • x.toW12⟩
  one_smul x := H1ZeroMeanGrad.ext (one_smul ℂ x.toW12)
  mul_smul c d x := H1ZeroMeanGrad.ext (mul_smul c d x.toW12)
  smul_zero c := H1ZeroMeanGrad.ext (smul_zero c)
  smul_add c x y := H1ZeroMeanGrad.ext (smul_add c x.toW12 y.toW12)
  add_smul c d x := H1ZeroMeanGrad.ext (add_smul c d x.toW12)
  zero_smul x := H1ZeroMeanGrad.ext (zero_smul ℂ x.toW12)

namespace H1ZeroMeanGrad
section Algebraic
variable {L : ℝ}

@[simp] theorem toW12_zero : (0 : H1ZeroMeanGrad L).toW12 = 0 := rfl
@[simp] theorem toW12_add (x y : H1ZeroMeanGrad L) : (x + y).toW12 = x.toW12 + y.toW12 := rfl
@[simp] theorem toW12_neg (x : H1ZeroMeanGrad L) : (-x).toW12 = -x.toW12 := rfl
@[simp] theorem toW12_sub (x y : H1ZeroMeanGrad L) : (x - y).toW12 = x.toW12 - y.toW12 := rfl
@[simp] theorem toW12_smul (c : ℂ) (x : H1ZeroMeanGrad L) : (c • x).toW12 = c • x.toW12 := rfl

/-- Value of `u : H1ZeroMeanGrad L` in `L_*²(0, L; ℂ)`. -/
def valZeroMean (u : H1ZeroMeanGrad L) : zeroMeanL2Submodule 0 L :=
  ⟨W12Complex.value u.toW12.1, (mem_zeroMeanW12Submodule_iff _).mp u.toW12.2⟩

/-- Value of `u : H1ZeroMeanGrad L` in `L²(0, L; ℂ)`. -/
def val (u : H1ZeroMeanGrad L) : L2Interval L := W12Complex.value u.toW12.1

/-- Weak derivative of `u : H1ZeroMeanGrad L` in `L²(0, L; ℂ)`. -/
def deriv (u : H1ZeroMeanGrad L) : L2Interval L := W12Complex.deriv u.toW12.1

theorem val_def (u : H1ZeroMeanGrad L) : val u = W12Complex.value u.toW12.1 := by rfl
theorem deriv_def (u : H1ZeroMeanGrad L) : deriv u = W12Complex.deriv u.toW12.1 := by rfl
@[simp] theorem valZeroMean_coe (u : H1ZeroMeanGrad L) :
    (valZeroMean u : L2Interval L) = val u := by rfl

@[simp] theorem val_zero : val (0 : H1ZeroMeanGrad L) = 0 := by
  rw [val_def, toW12_zero, ZeroMemClass.coe_zero, ← W12Complex.valueL_apply, map_zero]
@[simp] theorem val_add (u v : H1ZeroMeanGrad L) : val (u + v) = val u + val v := by
  simp [val_def, ← W12Complex.valueL_apply, map_add]
@[simp] theorem val_sub (u v : H1ZeroMeanGrad L) : val (u - v) = val u - val v := by
  simp [val_def, ← W12Complex.valueL_apply, map_sub]
@[simp] theorem val_neg (u : H1ZeroMeanGrad L) : val (-u) = -val u := by
  simp [val_def, ← W12Complex.valueL_apply, map_neg]
@[simp] theorem val_smul (c : ℂ) (u : H1ZeroMeanGrad L) : val (c • u) = c • val u := by
  simp [val_def, ← W12Complex.valueL_apply, map_smul]

@[simp] theorem deriv_zero : deriv (0 : H1ZeroMeanGrad L) = 0 := by simp [deriv_def]
@[simp] theorem deriv_add (u v : H1ZeroMeanGrad L) : deriv (u + v) = deriv u + deriv v := by
  simp [deriv_def]
@[simp] theorem deriv_sub (u v : H1ZeroMeanGrad L) : deriv (u - v) = deriv u - deriv v := by
  simp [deriv_def]
@[simp] theorem deriv_neg (u : H1ZeroMeanGrad L) : deriv (-u) = -deriv u := by
  simp [deriv_def]
@[simp] theorem deriv_smul (c : ℂ) (u : H1ZeroMeanGrad L) : deriv (c • u) = c • deriv u := by
  simp [deriv_def]

/-- Injectivity of `H1ZeroMeanGrad.deriv` when `0 < L` (by Poincaré–Wirtinger). -/
theorem deriv_injective {L : ℝ} (hL : 0 < L) : Function.Injective (deriv (L := L)) := by
  rw [Function.Injective]
  intro u v huv
  have hsub : deriv (u - v) = 0 := by rw [deriv_sub, huv, sub_self]
  have hpoinc :=
    W12Complex.norm_value_le_mul_norm_deriv_of_mem_zeroMeanW12Submodule hL (u - v).toW12.2
  rw [show W12Complex.deriv (u - v).toW12.1 = deriv (u - v) from rfl, hsub, norm_zero,
    mul_zero] at hpoinc
  have hval0 : W12Complex.value (u - v).toW12.1 = 0 := norm_le_zero_iff.mp hpoinc
  have h0 : u - v = 0 := H1ZeroMeanGrad.ext (Subtype.ext (W12Complex.ext_value (by
    simpa only [← W12Complex.valueL_apply, toW12_zero, ZeroMemClass.coe_zero, map_zero] using
      hval0)))
  exact sub_eq_zero.mp h0

end Algebraic

section InnerProduct

/-- Core inner-product data on `H1ZeroMeanGrad L` from `0 < L`. -/
@[expose, instance_reducible]
def core {L : ℝ} (hL : 0 < L) : InnerProductSpace.Core ℂ (H1ZeroMeanGrad L) where
  inner u v := ⟪deriv u, deriv v⟫_ℂ
  conj_inner_symm u v := inner_conj_symm _ _
  re_inner_nonneg u := inner_self_nonneg
  definite u hu := by
    have h0 : deriv u = 0 := inner_self_eq_zero.mp hu
    exact deriv_injective hL (h0.trans deriv_zero.symm)
  add_left u v w := by rw [deriv_add, inner_add_left]
  smul_left u v c := by rw [deriv_smul, inner_smul_left]

end InnerProduct
end H1ZeroMeanGrad

/-- Normed additive commutative group structure on `H1ZeroMeanGrad L` (from `Fact (0 < L)`). -/
scoped instance H1ZeroMeanGrad.toNormedAddCommGroup (L : ℝ) [hL : Fact (0 < L)] :
    NormedAddCommGroup (H1ZeroMeanGrad L) :=
  (H1ZeroMeanGrad.core hL.out).toNormedAddCommGroup

/-- Complex inner product space structure on `H1ZeroMeanGrad L` with gradient norm
`‖u‖ = ‖u_x‖_{L²}`. -/
scoped instance H1ZeroMeanGrad.toInnerProductSpace (L : ℝ) [hL : Fact (0 < L)] :
    InnerProductSpace ℂ (H1ZeroMeanGrad L) :=
  InnerProductSpace.ofCore (H1ZeroMeanGrad.core hL.out).toCore

namespace H1ZeroMeanGrad
section InnerProduct

theorem inner_eq {L : ℝ} [hL : Fact (0 < L)] (u v : H1ZeroMeanGrad L) :
    ⟪u, v⟫_ℂ = ⟪deriv u, deriv v⟫_ℂ := by rfl

@[simp]
theorem norm_eq_norm_deriv {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroMeanGrad L) :
    ‖u‖ = ‖deriv u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    inner_eq, norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Poincaré–Wirtinger inequality on `H1ZeroMeanGrad L`: `‖val u‖ ≤ L * ‖u‖`. -/
theorem norm_val_le {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroMeanGrad L) :
    ‖val u‖ ≤ L * ‖u‖ := by
  rw [norm_eq_norm_deriv, val_def, deriv_def]
  simpa only [sub_zero] using
    W12Complex.norm_value_le_mul_norm_deriv_of_mem_zeroMeanW12Submodule hL.out u.toW12.2

/-- Norm control from `W^{1,2}` to `H1ZeroMeanGrad L`: `‖u‖ ≤ ‖u.toW12‖`. -/
theorem norm_le_norm_w12 {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroMeanGrad L) :
    ‖u‖ ≤ ‖u.toW12‖ := by
  rw [norm_eq_norm_deriv, deriv_def]
  exact W12Complex.norm_deriv_le u.toW12.1

/-- Norm control from `H1ZeroMeanGrad L` to `W^{1,2}`: `‖u.toW12‖ ≤ (L + 1) * ‖u‖`. -/
theorem norm_w12_le {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroMeanGrad L) :
    ‖u.toW12‖ ≤ (L + 1) * ‖u‖ := by
  have hsq : ‖u.toW12‖ ^ 2 ≤ ((L + 1) * ‖u‖) ^ 2 := by
    change ‖u.toW12.1‖ ^ 2 ≤ _
    rw [W12Complex.norm_sq_eq_value_add_deriv]
    have hp := norm_val_le u
    rw [val_def, norm_eq_norm_deriv, deriv_def] at hp
    have hL0 : 0 ≤ L := hL.out.le
    have hval2 : ‖W12Complex.value u.toW12.1‖ ^ 2 ≤ (L * ‖W12Complex.deriv u.toW12.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [norm_eq_norm_deriv, deriv_def]
    nlinarith [sq_nonneg ‖W12Complex.deriv u.toW12.1‖, hL0]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith [hL.out]) (norm_nonneg _)) hsq

private theorem completeSpace_aux {L : ℝ} [hL : Fact (0 < L)] :
    CompleteSpace (H1ZeroMeanGrad L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hL1 : 0 < L + 1 := by linarith [hL.out]
  have hsW : CauchySeq (fun n ↦ (s n).toW12) := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs (ε / (L + 1)) (div_pos hε hL1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp_rw [dist_eq_norm] at hN ⊢
    calc ‖(s m).toW12 - (s n).toW12‖
        = ‖(s m - s n).toW12‖ := by rw [toW12_sub]
      _ ≤ (L + 1) * ‖s m - s n‖ := norm_w12_le (s m - s n)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hsW
  refine ⟨⟨w⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hw
  have h1 := norm_le_norm_w12 (s n - ⟨w⟩)
  rwa [toW12_sub] at h1

end InnerProduct
end H1ZeroMeanGrad

scoped instance H1ZeroMeanGrad.instCompleteSpace {L : ℝ} [hL : Fact (0 < L)] :
    CompleteSpace (H1ZeroMeanGrad L) :=
  H1ZeroMeanGrad.completeSpace_aux

namespace H1ZeroMeanGrad
section InnerProduct

/-- Continuous linear map `u ↦ u.val` from `H1ZeroMeanGrad L` to `L²(0, L; ℂ)`. -/
def valCLM (L : ℝ) [hL : Fact (0 < L)] : H1ZeroMeanGrad L →L[ℂ] L2Interval L :=
  LinearMap.mkContinuous
    { toFun := val
      map_add' := fun u v ↦ val_add u v
      map_smul' := fun c u ↦ by simp }
    L norm_val_le

@[simp] theorem valCLM_apply {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroMeanGrad L) :
    valCLM L u = val u := by rfl

/-- Continuous linear map `u ↦ u.deriv` from `H1ZeroMeanGrad L` to `L²(0, L; ℂ)`. -/
def derivCLM (L : ℝ) [hL : Fact (0 < L)] : H1ZeroMeanGrad L →L[ℂ] L2Interval L :=
  LinearMap.mkContinuous
    { toFun := deriv
      map_add' := fun u v ↦ deriv_add u v
      map_smul' := fun c u ↦ by simp }
    1 (fun u ↦ by change ‖deriv u‖ ≤ 1 * ‖u‖; rw [one_mul, norm_eq_norm_deriv])

@[simp] theorem derivCLM_apply {L : ℝ} [hL : Fact (0 < L)] (u : H1ZeroMeanGrad L) :
    derivCLM L u = deriv u := by rfl

end InnerProduct

end H1ZeroMeanGrad

end GradientSpaces

/-! ### 3. Complex Lax–Milgram Theorem -/

section ComplexLaxMilgram

/-- **Complex Lax–Milgram theorem**: on a complex Hilbert space `V`, if `B : V →L⋆[ℂ] V →L[ℂ] ℂ`
is a continuous sesquilinear form satisfying the coercivity lower bound `c * ‖u‖ ^ 2 ≤ (B u u).re`
with `0 < c`, then for every bounded linear functional `ℓ : StrongDual ℂ V` there exists a unique
`u : V` such that `B u v = ℓ v` for all `v : V`, and `c * ‖u‖ ≤ ‖ℓ‖`. -/
theorem existsUnique_of_coercive_sesquilinear {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (B : V →L⋆[ℂ] V →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ u : V, c * ‖u‖ ^ 2 ≤ (B u u).re) (ℓ : StrongDual ℂ V) :
    ∃! u : V, (∀ v : V, B u v = ℓ v) ∧ c * ‖u‖ ≤ ‖ℓ‖ := by
  let T : V →L[ℂ] V :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℂ V).symm (B u)
      map_add' := fun u₁ u₂ ↦ by rw [map_add, map_add]
      map_smul' := fun a u ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_self_apply]
      cont := ((InnerProductSpace.toDual ℂ V).symm.continuous).comp B.continuous }
  have hT_inner : ∀ u v : V, ⟪T u, v⟫_ℂ = B u v := fun u v ↦ by
    simp [T, InnerProductSpace.toDual_symm_apply]
  have hT_coer : ∀ u : V, c * ‖u‖ ^ 2 ≤ RCLike.re ⟪T u, u⟫_ℂ := fun u ↦ by
    rw [hT_inner]; exact hcoer u
  have hunit : IsUnit T := ContinuousLinearMap.isUnit_of_coercive T hc hT_coer
  let Tinv : V →L[ℂ] V := ((hunit.unit⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V)
  let y : V := (InnerProductSpace.toDual ℂ V).symm ℓ
  let u₀ : V := Tinv y
  have hTu₀ : T u₀ = y := by
    have h1 : (T * Tinv) y = (1 : V →L[ℂ] V) y := DFunLike.congr_fun hunit.mul_val_inv y
    simpa only [u₀, Tinv, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
  have hsol : ∀ v : V, B u₀ v = ℓ v := fun v ↦ by
    rw [← hT_inner, hTu₀, InnerProductSpace.toDual_symm_apply]
  have hbound : c * ‖u₀‖ ≤ ‖ℓ‖ := by
    have h1 := ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive T hT_coer u₀
    have hy_norm : ‖T u₀‖ = ‖ℓ‖ := by
      rw [hTu₀]
      exact (InnerProductSpace.toDual ℂ V).symm.norm_map ℓ
    rwa [hy_norm] at h1
  refine ⟨u₀, ⟨hsol, hbound⟩, ?_⟩
  rintro u₁ ⟨hu₁, -⟩
  have hT_eq : T u₁ = T u₀ := by
    apply ext_inner_right ℂ
    intro v
    rw [hT_inner, hT_inner, hu₁ v, hsol v]
  have hcomp : Tinv ∘L T = ContinuousLinearMap.id ℂ V := by
    simpa only [Tinv, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      hunit.val_inv_mul
  have hinv1 := DFunLike.congr_fun hcomp u₁
  have hinv0 := DFunLike.congr_fun hcomp u₀
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv1 hinv0
  rw [← hinv1, hT_eq, hinv0]

end ComplexLaxMilgram

end Papers.arxiv_2606_12786

end
