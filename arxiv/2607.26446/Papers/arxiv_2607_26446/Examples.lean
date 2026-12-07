module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Hanfeng Li, Ruiwen Li, "On the
   denseness of distal points", arXiv:2607.26446v1, https://arxiv.org/abs/2607.26446v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2607_26446.PointDistalRadical

import PaperLib.Topology.Algebra.Group.BohrTopology
import Mathlib.Data.Rat.Encodable
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Papers.arxiv_2607_26446.DistalDenseness
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Metabelian Semidirect Product Examples $G_1$ and $G_2$

This module formalizes the two contrasting rational semidirect product examples (Examples 4.6 and
5.13) of Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of distal points*
(`arXiv:2607.26446v1`), together with genuine-carrier counterexamples and sharp 2-step solvable
(metabelian) repairs for the nilpotency assertions on $G_1$ and $G_2$:

- **Semidirect product groups** (`PrimeFreeRat p`, `ExampleG1 p`, `ExampleG2`,
  `embedExampleG1IntoG2`): $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ for a prime $p$ and
  $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$.
- **Non-nilpotency counterexamples and 2-step solvable repairs** (`center_exampleG1_eq_bot`,
  `not_isNilpotent_exampleG1`, `derivedSeries_exampleG1_two`, `isSolvable_exampleG1`,
  `center_exampleG2_eq_bot`, `not_isNilpotent_exampleG2`, `derivedSeries_exampleG2_two`,
  `isSolvable_exampleG2`): because $-1 \in \mathbb{Z}_{(p)}^\times \le \mathbb{Q}^\times$ inverts
  $\mathbb{Q}$, both $G_1$ and $G_2$ have trivial center and are not nilpotent, while both satisfy
  `Subgroup.derivedSeries _ 2 = ⊥` (2-step solvable / metabelian).
- **Effective distal $p$-adic solenoid action and non-MAP property of $G_1$** (`padicAddChar`,
  `ExampleG1Space`, `isDistal_exampleG1Space`, `hasTrivialStabilizer_exampleG1Space_basePt`,
  `isEffectiveAction_exampleG1Space`, `dense_isDistalPoint_exampleG1`, `not_isMAP_exampleG1`):
  Abels' compact metrizable $G_1$-space $\mathbb{Z}_p^\times \times \mathbb{T}^{\mathbb{Z}}$ gives
  denseness of distal points in $(2^{G_1}, G_1)$, whereas $G_1$ is not maximally almost periodic.
- **Point-distal radical and non-denseness of distal points for $G_2$** (`normalQ`,
  `pointDistalKernel_normalQ_eq`, `pointDistalRadical_exampleG2_eq_normalQ`,
  `pointDistalRadical_exampleG2_ne_bot`, `not_dense_isDistalPoint_exampleG2`,
  `not_isMAP_exampleG2`): the point-distal radical of $G_2$ equals its normal subgroup
  $\mathbb{Q} \neq \bot$, so distal points are not dense in $(2^{G_2}, G_2)$ and $G_2$ is not MAP.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Uniformity

namespace Papers.arxiv_2607_26446

/-! ### 1. Semidirect Product Groups $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ and
$G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ -/

/-- Multiplicative automorphism action of $\mathbb{Q}^\times$ on the additive group $\mathbb{Q}$
(represented multiplicatively as `Multiplicative ℚ`) via rational multiplication. -/
def ratMulAut : ℚˣ →* MulAut (Multiplicative ℚ) where
  toFun r :=
    { toFun q := Multiplicative.ofAdd ((r : ℚ) * Multiplicative.toAdd q)
      invFun q := Multiplicative.ofAdd (((r⁻¹ : ℚˣ) : ℚ) * Multiplicative.toAdd q)
      left_inv q := by simp
      right_inv q := by simp
      map_mul' q₁ q₂ := by simp [mul_add] }
  map_one' := by ext q; simp
  map_mul' r₁ r₂ := by ext q; simp [mul_assoc]

/-- Evaluation of `ratMulAut` in additive coordinates. -/
@[simp, grind =] theorem toAdd_ratMulAut_apply (r : ℚˣ) (q : Multiplicative ℚ) :
    Multiplicative.toAdd (ratMulAut r q) = (r : ℚ) * Multiplicative.toAdd q := by rfl

/-- Evaluation of `ratMulAut` on `Multiplicative.ofAdd`. -/
@[simp, grind =] theorem ratMulAut_ofAdd (r : ℚˣ) (q : ℚ) :
    ratMulAut r (Multiplicative.ofAdd q) = Multiplicative.ofAdd ((r : ℚ) * q) := by rfl

/-- For a prime $p$, the subgroup $G = \mathbb{Z}_{(p)}^\times \le \mathbb{Q}^\times$ of nonzero
rational numbers expressible as $a / b$ with $a, b \in \mathbb{Z}$ not divisible by $p$. -/
def PrimeFreeRat (p : ℕ) [Fact p.Prime] : Subgroup ℚˣ where
  carrier := {r : ℚˣ | ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ (r : ℚ) = (a : ℚ) / (b : ℚ)}
  one_mem' := by
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    exact ⟨1, 1, hp.not_dvd_one, hp.not_dvd_one, by norm_num⟩
  mul_mem' := by
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    rintro r₁ r₂ ⟨a₁, b₁, ha₁, hb₁, hr₁⟩ ⟨a₂, b₂, ha₂, hb₂, hr₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, fun h ↦ (hp.dvd_or_dvd h).elim ha₁ ha₂,
      fun h ↦ (hp.dvd_or_dvd h).elim hb₁ hb₂, ?_⟩
    rw [Units.val_mul, hr₁, hr₂]; push_cast; ring
  inv_mem' := by
    rintro r ⟨a, b, ha, hb, hr⟩
    refine ⟨b, a, hb, ha, ?_⟩
    rw [Units.val_inv_eq_inv_val, hr, inv_div]

/-- Membership characterization for `PrimeFreeRat p`. -/
@[simp, grind =] theorem mem_primeFreeRat_iff {p : ℕ} [Fact p.Prime] {r : ℚˣ} :
    r ∈ PrimeFreeRat p ↔
      ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ (r : ℚ) = (a : ℚ) / (b : ℚ) := by rfl

/-- The unit $-1 \in \mathbb{Q}^\times$ belongs to `PrimeFreeRat p` for every prime $p$. -/
theorem neg_one_mem_primeFreeRat (p : ℕ) [Fact p.Prime] : (-1 : ℚˣ) ∈ PrimeFreeRat p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  exact ⟨-1, 1, fun h ↦ hp.not_dvd_one (dvd_neg.mp h), hp.not_dvd_one, by norm_num⟩

/-- The semidirect product $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ for a prime $p$. -/
abbrev ExampleG1 (p : ℕ) [Fact p.Prime] : Type :=
  Multiplicative ℚ ⋊[ratMulAut.comp (PrimeFreeRat p).subtype] PrimeFreeRat p

/-- The semidirect product $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$. -/
abbrev ExampleG2 : Type := Multiplicative ℚ ⋊[ratMulAut] ℚˣ

/-- Canonical injective group homomorphism embedding $G_1 = \mathbb{Q} \rtimes
\mathbb{Z}_{(p)}^\times$ into $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$. -/
def embedExampleG1IntoG2 (p : ℕ) [Fact p.Prime] : ExampleG1 p →* ExampleG2 :=
  SemidirectProduct.map (MonoidHom.id (Multiplicative ℚ)) (PrimeFreeRat p).subtype fun _ ↦ rfl

/-- Injectivity of `embedExampleG1IntoG2 p`. -/
theorem embedExampleG1IntoG2_injective (p : ℕ) [Fact p.Prime] :
    Injective (embedExampleG1IntoG2 p) := fun _ _ h ↦
  SemidirectProduct.ext
    (by simpa [embedExampleG1IntoG2] using congrArg SemidirectProduct.left h)
    (Subtype.ext (by simpa [embedExampleG1IntoG2] using congrArg SemidirectProduct.right h))

/-- Scoped countability instance for `ExampleG1 p`. -/
scoped instance instCountableExampleG1 (p : ℕ) [Fact p.Prime] : Countable (ExampleG1 p) := by
  have _ : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
  have _ : Countable ℚˣ := Units.val_injective.countable
  exact (SemidirectProduct.equivProd (N := Multiplicative ℚ) (G := PrimeFreeRat p)
    (φ := ratMulAut.comp (PrimeFreeRat p).subtype)).injective.countable

/-- Scoped countability instance for `ExampleG2`. -/
scoped instance instCountableExampleG2 : Countable ExampleG2 := by
  have _ : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
  have _ : Countable ℚˣ := Units.val_injective.countable
  exact (SemidirectProduct.equivProd (N := Multiplicative ℚ) (G := ℚˣ)
    (φ := ratMulAut)).injective.countable

/-- Scoped discrete topology on `ExampleG1 p`. -/
scoped instance instTopologicalSpaceExampleG1 (p : ℕ) [Fact p.Prime] :
    TopologicalSpace (ExampleG1 p) := ⊥

/-- Scoped discrete-topology witness on `ExampleG1 p`. -/
scoped instance instDiscreteTopologyExampleG1 (p : ℕ) [Fact p.Prime] :
    DiscreteTopology (ExampleG1 p) := ⟨rfl⟩

/-- Scoped discrete topology on `ExampleG2`. -/
scoped instance instTopologicalSpaceExampleG2 : TopologicalSpace ExampleG2 := ⊥

/-- Scoped discrete-topology witness on `ExampleG2`. -/
scoped instance instDiscreteTopologyExampleG2 : DiscreteTopology ExampleG2 := ⟨rfl⟩

/-- Countability of `ExampleG1 p`. -/
theorem countable_exampleG1 (p : ℕ) [Fact p.Prime] : Countable (ExampleG1 p) := inferInstance

/-- Countability of `ExampleG2`. -/
theorem countable_exampleG2 : Countable ExampleG2 := inferInstance

/-- Nontriviality of `ExampleG1 p`. -/
theorem nontrivial_exampleG1 (p : ℕ) [Fact p.Prime] : Nontrivial (ExampleG1 p) :=
  ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), 1, fun h ↦
    one_ne_zero (congrArg (fun g : ExampleG1 p ↦ Multiplicative.toAdd g.left) h)⟩

/-- Nontriviality of `ExampleG2`. -/
theorem nontrivial_exampleG2 : Nontrivial ExampleG2 :=
  ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), 1, fun h ↦
    one_ne_zero (congrArg (fun g : ExampleG2 ↦ Multiplicative.toAdd g.left) h)⟩

/-! ### 2. Non-Nilpotency Counterexamples and 2-Step Solvable (Metabelian) Repairs -/

private theorem center_semidirect_eq_bot {R : Type*} [CommGroup R] (ι : R →* ℚˣ)
    (hι_inj : Injective ι) (r_neg : R) (hr_neg : (ι r_neg : ℚ) = -1) :
    Subgroup.center (Multiplicative ℚ ⋊[ratMulAut.comp ι] R) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  have hc1 := Subgroup.mem_center_iff.mp hx (SemidirectProduct.inl (Multiplicative.ofAdd 1))
  have hl1 : 1 + Multiplicative.toAdd x.left =
      Multiplicative.toAdd x.left + (ι x.right : ℚ) * 1 := by
    have h := congrArg
      (fun g : Multiplicative ℚ ⋊[ratMulAut.comp ι] R ↦ Multiplicative.toAdd g.left) hc1
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, MonoidHom.comp_apply,
      toAdd_mul, toAdd_ofAdd, toAdd_ratMulAut_apply] using h
  have hright1 : x.right = 1 := hι_inj (Units.ext (by rw [map_one, Units.val_one]; linarith))
  have hc2 := Subgroup.mem_center_iff.mp hx (SemidirectProduct.inr r_neg)
  have hl2 : (ι r_neg : ℚ) * Multiplicative.toAdd x.left = Multiplicative.toAdd x.left := by
    have h := congrArg
      (fun g : Multiplicative ℚ ⋊[ratMulAut.comp ι] R ↦ Multiplicative.toAdd g.left) hc2
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, hright1, map_one, MulAut.one_apply, MonoidHom.comp_apply,
      toAdd_mul, toAdd_one, toAdd_ratMulAut_apply, zero_add, add_zero] using h
  rw [hr_neg] at hl2
  have hleft1 : x.left = 1 := Multiplicative.toAdd.injective (by rw [toAdd_one]; linarith)
  exact SemidirectProduct.ext hleft1 hright1

private theorem derivedSeries_semidirect_two {R : Type*} [CommGroup R]
    (φ : R →* MulAut (Multiplicative ℚ)) :
    Subgroup.derivedSeries (Multiplicative ℚ ⋊[φ] R) 2 = ⊥ := by
  let G := Multiplicative ℚ ⋊[φ] R
  have h1 : Subgroup.derivedSeries G 1 ≤ (SemidirectProduct.inl : Multiplicative ℚ →* G).range := by
    rw [Subgroup.derivedSeries_one, SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Subgroup.commutator_le.mpr fun a _ b _ ↦ by
      simp [MonoidHom.mem_ker, commutatorElement_def]
  have h2 : Subgroup.derivedSeries G 2 ≤
      ⁅(SemidirectProduct.inl : Multiplicative ℚ →* G).range,
        (SemidirectProduct.inl : Multiplicative ℚ →* G).range⁆ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mono h1 h1
  refine le_bot_iff.mp (h2.trans (Subgroup.commutator_le.mpr ?_))
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
  rw [Subgroup.mem_bot, commutatorElement_def, ← map_inv, ← map_inv, ← map_mul, ← map_mul,
    ← map_mul, mul_right_comm q₁ q₂ q₁⁻¹, mul_inv_cancel_right, mul_inv_cancel, map_one]

/-- The center of $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ is trivial. -/
theorem center_exampleG1_eq_bot (p : ℕ) [Fact p.Prime] : Subgroup.center (ExampleG1 p) = ⊥ :=
  center_semidirect_eq_bot (PrimeFreeRat p).subtype Subtype.val_injective
    ⟨-1, neg_one_mem_primeFreeRat p⟩ (by norm_num)

/-- **Counterexample to nilpotency of $G_1$**: for every prime $p$, the semidirect product
$G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ is not nilpotent. -/
theorem not_isNilpotent_exampleG1 (p : ℕ) [Fact p.Prime] : ¬ Group.IsNilpotent (ExampleG1 p) := by
  intro hnil
  have _ : Nontrivial (ExampleG1 p) := nontrivial_exampleG1 p
  exact @Group.IsNilpotent.center_ne_bot (ExampleG1 p) _ _ hnil (center_exampleG1_eq_bot p)

/-- **Sharp metabelian repair for $G_1$**: the second derived subgroup of
$G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ is trivial
(`Subgroup.derivedSeries _ 2 = ⊥`). -/
theorem derivedSeries_exampleG1_two (p : ℕ) [Fact p.Prime] :
    Subgroup.derivedSeries (ExampleG1 p) 2 = ⊥ :=
  derivedSeries_semidirect_two _

/-- **Solvability of $G_1$**: for every prime $p$,
$G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ is solvable (2-step solvable / metabelian). -/
theorem isSolvable_exampleG1 (p : ℕ) [Fact p.Prime] : Group.IsSolvable (ExampleG1 p) :=
  ⟨⟨2, derivedSeries_exampleG1_two p⟩⟩

/-- The center of $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ is trivial. -/
theorem center_exampleG2_eq_bot : Subgroup.center ExampleG2 = ⊥ :=
  center_semidirect_eq_bot (MonoidHom.id ℚˣ) injective_id (-1) (by norm_num)

/-- **Counterexample to nilpotency of $G_2$**: the semidirect product
$G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ is not nilpotent. -/
theorem not_isNilpotent_exampleG2 : ¬ Group.IsNilpotent ExampleG2 := by
  intro hnil
  have _ : Nontrivial ExampleG2 := nontrivial_exampleG2
  exact @Group.IsNilpotent.center_ne_bot ExampleG2 _ _ hnil center_exampleG2_eq_bot

/-- **Sharp metabelian repair for $G_2$**: the second derived subgroup of
$G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ is trivial (`Subgroup.derivedSeries _ 2 = ⊥`). -/
theorem derivedSeries_exampleG2_two : Subgroup.derivedSeries ExampleG2 2 = ⊥ :=
  derivedSeries_semidirect_two _

/-- **Solvability of $G_2$**: $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ is solvable (2-step
solvable / metabelian). -/
theorem isSolvable_exampleG2 : Group.IsSolvable ExampleG2 :=
  ⟨⟨2, derivedSeries_exampleG2_two⟩⟩

/-! ### 3. Effective Distal $p$-Adic Action and Non-MAP Property of $G_1$ -/

private theorem exists_pow_p_rat_approx (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ (k : ℕ) (a : ℤ), ‖x - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have htend : Tendsto (fun k : ℕ ↦ ‖(p : ℚ_[p])‖ ^ k * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt).mul_const ‖x‖
  obtain ⟨k, hk_lt⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have hk_norm : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
    rw [norm_mul, norm_pow]; exact le_of_lt hk_lt
  let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, hk_norm⟩
  let m : ℕ := PadicInt.appr y k
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k y)
  have hp_ne : (p : ℚ_[p]) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hval : (p : ℚ_[p]) ^ k * x - (m : ℚ_[p]) = (p : ℚ_[p]) ^ k * (w : ℚ_[p]) := by
    have h1 := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hw
    rw [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast] at h1
    exact h1
  have hx_eq : x - ((m : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ k = (w : ℚ_[p]) := by
    apply mul_left_cancel₀ hp_ne
    rw [mul_sub, mul_div_cancel₀ _ hp_ne, Int.cast_natCast, hval]
  refine ⟨k, m, ?_⟩
  rw [hx_eq]; exact w.2

private theorem unitAddCircle_rat_eq_of_pow_p_norm_le_one {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    {k : ℕ} {n : ℤ} (hn : (p : ℚ) ^ k * (q₁ - q₂) = n)
    (hnorm : ‖((q₁ - q₂ : ℚ) : ℚ_[p])‖ ≤ 1) :
    ((q₁ : ℝ) : UnitAddCircle) = ((q₂ : ℝ) : UnitAddCircle) := by
  have hden : (q₁ - q₂).den = 1 :=
    Padic.den_eq_one_of_pow_mul_eq_of_norm_rat_le_one hn hnorm
  have hnum : ((q₁ - q₂).num : ℚ) = q₁ - q₂ := Rat.intCast_num_of_den_eq_one hden
  have hzero : (((q₁ - q₂ : ℚ) : ℝ) : UnitAddCircle) = 0 := by
    rw [← hnum, Rat.cast_intCast]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(q₁ - q₂).num, by simp⟩
  rw [Rat.cast_sub, AddCircle.coe_sub, sub_eq_zero] at hzero
  exact hzero

private theorem norm_rat_sub_le_one_of_approx {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} {q₁ q₂ : ℚ}
    (h₁ : ‖x - (q₁ : ℚ_[p])‖ ≤ 1) (h₂ : ‖x - (q₂ : ℚ_[p])‖ ≤ 1) :
    ‖((q₁ - q₂ : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have heq : ((q₁ - q₂ : ℚ) : ℚ_[p]) = (x - (q₂ : ℚ_[p])) - (x - (q₁ : ℚ_[p])) := by
    push_cast; ring
  rw [heq, sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le h₂ ((norm_neg _).le.trans h₁))

/-- Tate's continuous additive character $\chi_p : \mathbb{Q}_p \to \mathbb{R}/\mathbb{Z}$ sending
$x \in \mathbb{Q}_p$ to $(a / p^k) \bmod \mathbb{Z}$ whenever $x - a / p^k \in \mathbb{Z}_p$. -/
noncomputable def padicAddChar (p : ℕ) [Fact p.Prime] : ℚ_[p] →+ UnitAddCircle where
  toFun x :=
    let k := Classical.choose (exists_pow_p_rat_approx p x)
    let a := Classical.choose (Classical.choose_spec (exists_pow_p_rat_approx p x))
    ((((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℝ) : UnitAddCircle)
  map_zero' := by
    let k := Classical.choose (exists_pow_p_rat_approx p 0)
    let a := Classical.choose (Classical.choose_spec (exists_pow_p_rat_approx p 0))
    have hk : ‖(0 : ℚ_[p]) - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 :=
      Classical.choose_spec (Classical.choose_spec (exists_pow_p_rat_approx p 0))
    have hq : ‖(0 : ℚ_[p]) - (((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p])‖ ≤ 1 := by
      simpa using hk
    have hp_ne : (p : ℚ) ^ k ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hmul : (p : ℚ) ^ k * ((a : ℚ) / (p : ℚ) ^ k - 0) = (a : ℤ) := by
      rw [sub_zero, mul_div_cancel₀ _ hp_ne]
    have h00 : ‖(0 : ℚ_[p]) - ((0 : ℚ) : ℚ_[p])‖ ≤ 1 := by simp
    have heq := unitAddCircle_rat_eq_of_pow_p_norm_le_one hmul
      (norm_rat_sub_le_one_of_approx hq h00)
    simpa only [Rat.cast_zero, AddCircle.coe_zero] using heq
  map_add' x₁ x₂ := by
    let k₁ := Classical.choose (exists_pow_p_rat_approx p x₁)
    let a₁ := Classical.choose (Classical.choose_spec (exists_pow_p_rat_approx p x₁))
    have h₁ : ‖x₁ - (((a₁ : ℚ) / (p : ℚ) ^ k₁ : ℚ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Classical.choose_spec (Classical.choose_spec (exists_pow_p_rat_approx p x₁))
    let k₂ := Classical.choose (exists_pow_p_rat_approx p x₂)
    let a₂ := Classical.choose (Classical.choose_spec (exists_pow_p_rat_approx p x₂))
    have h₂ : ‖x₂ - (((a₂ : ℚ) / (p : ℚ) ^ k₂ : ℚ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Classical.choose_spec (Classical.choose_spec (exists_pow_p_rat_approx p x₂))
    let k₃ := Classical.choose (exists_pow_p_rat_approx p (x₁ + x₂))
    let a₃ := Classical.choose (Classical.choose_spec (exists_pow_p_rat_approx p (x₁ + x₂)))
    have h₃ : ‖x₁ + x₂ - (((a₃ : ℚ) / (p : ℚ) ^ k₃ : ℚ) : ℚ_[p])‖ ≤ 1 := by
      simpa using
        Classical.choose_spec (Classical.choose_spec (exists_pow_p_rat_approx p (x₁ + x₂)))
    let q₁ : ℚ := (a₁ : ℚ) / (p : ℚ) ^ k₁
    let q₂ : ℚ := (a₂ : ℚ) / (p : ℚ) ^ k₂
    let q₃ : ℚ := (a₃ : ℚ) / (p : ℚ) ^ k₃
    have h₁₂ : ‖x₁ + x₂ - ((q₁ + q₂ : ℚ) : ℚ_[p])‖ ≤ 1 := by
      have heq : x₁ + x₂ - ((q₁ + q₂ : ℚ) : ℚ_[p]) =
          (x₁ - (q₁ : ℚ_[p])) + (x₂ - (q₂ : ℚ_[p])) := by push_cast; ring
      rw [heq]; exact (Padic.nonarchimedean _ _).trans (max_le h₁ h₂)
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hmul : (p : ℚ) ^ (k₁ + k₂ + k₃) * (q₃ - (q₁ + q₂)) =
        ((a₃ * (p : ℤ) ^ (k₁ + k₂) - a₁ * (p : ℤ) ^ (k₂ + k₃) -
          a₂ * (p : ℤ) ^ (k₁ + k₃) : ℤ) : ℚ) := by
      dsimp [q₁, q₂, q₃]; push_cast
      rw [pow_add, pow_add, pow_add, pow_add]
      field_simp [pow_ne_zero _ hp0]; ring
    have heq := unitAddCircle_rat_eq_of_pow_p_norm_le_one hmul
      (norm_rat_sub_le_one_of_approx h₃ h₁₂)
    change ((q₃ : ℝ) : UnitAddCircle) = ((q₁ : ℝ) : UnitAddCircle) + ((q₂ : ℝ) : UnitAddCircle)
    rw [heq, Rat.cast_add, AddCircle.coe_add]

/-- Kernel characterization of `padicAddChar p`: $\chi_p(x) = 0 \iff \|x\|_p \le 1$. -/
theorem padicAddChar_eq_zero_iff {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} :
    padicAddChar p x = 0 ↔ ‖x‖ ≤ 1 := by
  let k := Classical.choose (exists_pow_p_rat_approx p x)
  let a := Classical.choose (Classical.choose_spec (exists_pow_p_rat_approx p x))
  let q : ℚ := (a : ℚ) / (p : ℚ) ^ k
  have hxq : ‖x - (q : ℚ_[p])‖ ≤ 1 := by
    simpa [q] using Classical.choose_spec (Classical.choose_spec (exists_pow_p_rat_approx p x))
  have hdef : padicAddChar p x = ((q : ℝ) : UnitAddCircle) := rfl
  rw [hdef]
  refine ⟨fun h0 ↦ ?_, fun hx1 ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h0
    have hqm : q = (m : ℚ) := Rat.cast_injective (by simpa using hm.symm)
    have hq_le : ‖(q : ℚ_[p])‖ ≤ 1 := by rw [hqm, Rat.cast_intCast]; exact Padic.norm_int_le_one m
    have hx_split : x = (x - (q : ℚ_[p])) + (q : ℚ_[p]) := by ring
    rw [hx_split]; exact (Padic.nonarchimedean _ _).trans (max_le hxq hq_le)
  · have hp_ne : (p : ℚ) ^ k ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hmul : (p : ℚ) ^ k * (q - 0) = (a : ℤ) := by
      dsimp [q]; rw [sub_zero, mul_div_cancel₀ _ hp_ne]
    have h0x : ‖x - ((0 : ℚ) : ℚ_[p])‖ ≤ 1 := by simpa only [Rat.cast_zero, sub_zero] using hx1
    have heq := unitAddCircle_rat_eq_of_pow_p_norm_le_one hmul
      (norm_rat_sub_le_one_of_approx hxq h0x)
    simpa only [Rat.cast_zero, AddCircle.coe_zero] using heq

/-- Continuity of `padicAddChar p`. -/
theorem continuous_padicAddChar (p : ℕ) [Fact p.Prime] : Continuous (padicAddChar p) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
  have hle : ‖x - x₀‖ ≤ 1 := le_of_lt (Metric.mem_ball.mp hx)
  exact (sub_eq_zero.mp ((map_sub (padicAddChar p) x x₀).symm.trans
    (padicAddChar_eq_zero_iff.mpr hle))).symm

/-- Continuous injective solenoid homomorphism $\Phi_p : \mathbb{Q}_p \to \mathbb{T}^{\mathbb{Z}}$
sending $x \in \mathbb{Q}_p$ to $n \mapsto \chi_p(p^n x)$. -/
noncomputable def padicSolenoidHom (p : ℕ) [Fact p.Prime] : ℚ_[p] →+ (ℤ → UnitAddCircle) where
  toFun x n := padicAddChar p ((p : ℚ_[p]) ^ n * x)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp [mul_add]

/-- Coordinate evaluation of `padicSolenoidHom p`. -/
@[simp, grind =] theorem padicSolenoidHom_apply {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (n : ℤ) :
    padicSolenoidHom p x n = padicAddChar p ((p : ℚ_[p]) ^ n * x) := by rfl

/-- Continuity of `padicSolenoidHom p`. -/
theorem continuous_padicSolenoidHom (p : ℕ) [Fact p.Prime] :
    Continuous (padicSolenoidHom p) :=
  continuous_pi fun _ ↦ (continuous_padicAddChar p).comp (continuous_const.mul continuous_id)

/-- Injectivity of `padicSolenoidHom p`. -/
theorem padicSolenoidHom_injective (p : ℕ) [Fact p.Prime] :
    Injective (padicSolenoidHom p) := by
  refine (injective_iff_map_eq_zero (padicSolenoidHom p)).mpr fun x hx ↦ ?_
  by_contra hx_ne
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have htend : Tendsto (fun k : ℕ ↦ ‖(p : ℚ_[p])‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hnorm_pos)).exists
  have h0 : padicAddChar p ((p : ℚ_[p]) ^ (-(k : ℤ)) * x) = 0 := congrFun hx (-(k : ℤ))
  have hle1 : ‖(p : ℚ_[p]) ^ (-(k : ℤ)) * x‖ ≤ 1 := padicAddChar_eq_zero_iff.mp h0
  rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow] at hle1
  have hp_pow_pos : 0 < ‖(p : ℚ_[p])‖ ^ k :=
    pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) k
  have hx_le : ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ k := by
    rwa [inv_mul_le_iff₀ hp_pow_pos, mul_one] at hle1
  exact not_lt_of_ge hx_le hk

/-- The compact metrizable group $\mathbb{Z}_p^\times$ realized as the closed unit hyperbola
$\{(u, v) \in \mathbb{Z}_p \times \mathbb{Z}_p : u v = 1\}$. -/
@[ext]
structure PadicUnitSpace (p : ℕ) [Fact p.Prime] where
  /-- Forward $p$-adic integer coordinate $u \in \mathbb{Z}_p$. -/
  val : ℤ_[p]
  /-- Inverse $p$-adic integer coordinate $v = u^{-1} \in \mathbb{Z}_p$. -/
  inv : ℤ_[p]
  /-- Unit identity $u v = 1$ in $\mathbb{Z}_p$. -/
  val_inv : val * inv = 1

/-- Coordinate embedding of `PadicUnitSpace p` into $\mathbb{Z}_p \times \mathbb{Z}_p$. -/
def PadicUnitSpace.toProd {p : ℕ} [Fact p.Prime] (u : PadicUnitSpace p) : ℤ_[p] × ℤ_[p] :=
  (u.val, u.inv)

/-- Evaluation of `PadicUnitSpace.toProd`. -/
@[simp, grind =] theorem PadicUnitSpace.toProd_apply {p : ℕ} [Fact p.Prime]
    (u : PadicUnitSpace p) : u.toProd = (u.val, u.inv) := by rfl

/-- Injectivity of `PadicUnitSpace.toProd`. -/
theorem PadicUnitSpace.toProd_injective (p : ℕ) [Fact p.Prime] :
    Injective (PadicUnitSpace.toProd (p := p)) := fun _ _ h ↦
  PadicUnitSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Metric space structure on `PadicUnitSpace p` inherited from
$\mathbb{Z}_p \times \mathbb{Z}_p$. -/
noncomputable instance instMetricSpacePadicUnitSpace (p : ℕ) [Fact p.Prime] :
    MetricSpace (PadicUnitSpace p) :=
  MetricSpace.induced PadicUnitSpace.toProd (PadicUnitSpace.toProd_injective p) inferInstance

private theorem isInducing_toProd_padicUnitSpace (p : ℕ) [Fact p.Prime] :
    Topology.IsInducing (PadicUnitSpace.toProd (p := p)) := ⟨rfl⟩

/-- Continuity of `PadicUnitSpace.val`. -/
theorem PadicUnitSpace.continuous_val (p : ℕ) [Fact p.Prime] :
    Continuous (PadicUnitSpace.val (p := p)) :=
  continuous_fst.comp (isInducing_toProd_padicUnitSpace p).continuous

/-- Continuity of `PadicUnitSpace.inv`. -/
theorem PadicUnitSpace.continuous_inv_coord (p : ℕ) [Fact p.Prime] :
    Continuous (PadicUnitSpace.inv (p := p)) :=
  continuous_snd.comp (isInducing_toProd_padicUnitSpace p).continuous

/-- Compactness of `PadicUnitSpace p`. -/
instance instCompactSpacePadicUnitSpace (p : ℕ) [Fact p.Prime] :
    CompactSpace (PadicUnitSpace p) := by
  have hrng : Set.range (PadicUnitSpace.toProd (p := p)) =
      {y : ℤ_[p] × ℤ_[p] | y.1 * y.2 = 1} := by
    ext y; refine ⟨?_, fun hy ↦ ⟨⟨y.1, y.2, hy⟩, rfl⟩⟩
    rintro ⟨u, rfl⟩; exact u.val_inv
  have hcl : IsClosed (Set.range (PadicUnitSpace.toProd (p := p))) := by
    rw [hrng]; exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  exact ⟨(isInducing_toProd_padicUnitSpace p).isCompact_iff.mpr
    (by rw [Set.image_univ]; exact hcl.isCompact)⟩

/-- Commutative group structure on `PadicUnitSpace p`. -/
noncomputable instance instCommGroupPadicUnitSpace (p : ℕ) [Fact p.Prime] :
    CommGroup (PadicUnitSpace p) where
  mul u v := ⟨u.val * v.val, u.inv * v.inv, by
    calc (u.val * v.val) * (u.inv * v.inv) = (u.val * u.inv) * (v.val * v.inv) := by ring
      _ = 1 := by rw [u.val_inv, v.val_inv, mul_one]⟩
  one := ⟨1, 1, mul_one 1⟩
  inv u := ⟨u.inv, u.val, mul_comm u.inv u.val ▸ u.val_inv⟩
  mul_assoc a b c := PadicUnitSpace.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := PadicUnitSpace.ext (one_mul _) (one_mul _)
  mul_one a := PadicUnitSpace.ext (mul_one _) (mul_one _)
  inv_mul_cancel a := PadicUnitSpace.ext (mul_comm a.inv a.val ▸ a.val_inv) a.val_inv
  mul_comm a b := PadicUnitSpace.ext (mul_comm _ _) (mul_comm _ _)

/-- Forward coordinate of `1 : PadicUnitSpace p`. -/
@[simp, grind =] theorem PadicUnitSpace.val_one {p : ℕ} [Fact p.Prime] :
    (1 : PadicUnitSpace p).val = 1 := by rfl

/-- Forward coordinate of `u * v` in `PadicUnitSpace p`. -/
@[simp, grind =] theorem PadicUnitSpace.val_mul {p : ℕ} [Fact p.Prime]
    (u v : PadicUnitSpace p) : (u * v).val = u.val * v.val := by rfl

/-- Forward coordinate of `u⁻¹` in `PadicUnitSpace p`. -/
@[simp, grind =] theorem PadicUnitSpace.val_inv_eq {p : ℕ} [Fact p.Prime]
    (u : PadicUnitSpace p) : (u⁻¹).val = u.inv := by rfl

/-- Inverse coordinate of `1 : PadicUnitSpace p`. -/
@[simp, grind =] theorem PadicUnitSpace.inv_one_eq {p : ℕ} [Fact p.Prime] :
    (1 : PadicUnitSpace p).inv = 1 := by rfl

/-- Topological group structure on `PadicUnitSpace p`. -/
instance instIsTopologicalGroupPadicUnitSpace (p : ℕ) [Fact p.Prime] :
    IsTopologicalGroup (PadicUnitSpace p) where
  continuous_mul := (isInducing_toProd_padicUnitSpace p).continuous_iff.mpr <|
    (((PadicUnitSpace.continuous_val p).comp continuous_fst).mul
      ((PadicUnitSpace.continuous_val p).comp continuous_snd)).prodMk
    (((PadicUnitSpace.continuous_inv_coord p).comp continuous_fst).mul
      ((PadicUnitSpace.continuous_inv_coord p).comp continuous_snd))
  continuous_inv := (isInducing_toProd_padicUnitSpace p).continuous_iff.mpr <|
    (PadicUnitSpace.continuous_inv_coord p).prodMk (PadicUnitSpace.continuous_val p)

private theorem padic_norm_primeFreeRat_eq_one {p : ℕ} [Fact p.Prime] (r : PrimeFreeRat p) :
    ‖((r.1 : ℚ) : ℚ_[p])‖ = 1 := by
  obtain ⟨a, b, ha, hb, hr⟩ := r.2
  have ha1 : ‖(a : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one a)
    (not_lt.mp fun hlt ↦ ha ((PadicInt.norm_int_lt_one_iff_dvd a).mp
      (by rwa [PadicInt.norm_def, PadicInt.coe_intCast])))
  have hb1 : ‖(b : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one b)
    (not_lt.mp fun hlt ↦ hb ((PadicInt.norm_int_lt_one_iff_dvd b).mp
      (by rwa [PadicInt.norm_def, PadicInt.coe_intCast])))
  rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, norm_div, ha1, hb1, div_one]

/-- Canonical injective group homomorphism embedding $\mathbb{Z}_{(p)}^\times$ into
$\mathbb{Z}_p^\times$ (`PadicUnitSpace p`). -/
noncomputable def embedPrimeFreeRat (p : ℕ) [Fact p.Prime] :
    PrimeFreeRat p →* PadicUnitSpace p where
  toFun r :=
    ⟨⟨((r.1 : ℚ) : ℚ_[p]), (padic_norm_primeFreeRat_eq_one r).le⟩,
      ⟨(((r⁻¹ : PrimeFreeRat p).1 : ℚ) : ℚ_[p]), (padic_norm_primeFreeRat_eq_one r⁻¹).le⟩,
      Subtype.ext (by
        change ((r.1 : ℚ) : ℚ_[p]) * (((r.1⁻¹ : ℚˣ) : ℚ) : ℚ_[p]) = 1
        rw [← Rat.cast_mul, Units.mul_inv, Rat.cast_one])⟩
  map_one' := PadicUnitSpace.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
  map_mul' r₁ r₂ := PadicUnitSpace.ext
    (Subtype.ext (by change (((r₁.1 * r₂.1 : ℚˣ) : ℚ) : ℚ_[p]) = _; push_cast; rfl))
    (Subtype.ext (by
      change ((((r₁.1 * r₂.1)⁻¹ : ℚˣ) : ℚ) : ℚ_[p]) = _
      rw [mul_inv_rev, mul_comm]; push_cast; rfl))

/-- Coercion to $\mathbb{Q}_p$ of `(embedPrimeFreeRat p r).val`. -/
@[simp, grind =] theorem coe_val_embedPrimeFreeRat {p : ℕ} [Fact p.Prime] (r : PrimeFreeRat p) :
    (((embedPrimeFreeRat p r).val : ℤ_[p]) : ℚ_[p]) = ((r.1 : ℚ) : ℚ_[p]) := by rfl

/-- Injectivity of `embedPrimeFreeRat p`. -/
theorem embedPrimeFreeRat_injective (p : ℕ) [Fact p.Prime] :
    Injective (embedPrimeFreeRat p) := fun r₁ r₂ h ↦ by
  have hq : ((r₁.1 : ℚ) : ℚ_[p]) = ((r₂.1 : ℚ) : ℚ_[p]) :=
    congrArg (fun u : PadicUnitSpace p ↦ (u.val : ℚ_[p])) h
  exact Subtype.ext (Units.ext (Rat.cast_injective hq))

/-- Abels' compact metrizable phase space $\mathbb{Z}_p^\times \times \mathbb{T}^{\mathbb{Z}}$ for
the group $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$. -/
abbrev ExampleG1Space (p : ℕ) [Fact p.Prime] : Type :=
  PadicUnitSpace p × (ℤ → UnitAddCircle)

/-- Metrizability of `ExampleG1Space p`. -/
instance instMetrizableSpaceExampleG1Space (p : ℕ) [Fact p.Prime] :
    MetrizableSpace (ExampleG1Space p) := by
  let _ : ∀ _ : ℤ, UniformSpace UnitAddCircle := fun _ ↦ inferInstance
  have _ : MetrizableSpace (ℤ → UnitAddCircle) := by
    have _ := fun _ : ℤ ↦
      TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated UnitAddCircle
    let _ := fun _ : ℤ ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity UnitAddCircle
    infer_instance
  infer_instance

/-- Continuous distal action of $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ on
`ExampleG1Space p = PadicUnitSpace p × (ℤ → UnitAddCircle)`. -/
noncomputable instance instMulActionExampleG1Space (p : ℕ) [Fact p.Prime] :
    MulAction (ExampleG1 p) (ExampleG1Space p) where
  smul g x :=
    let u' : PadicUnitSpace p := embedPrimeFreeRat p g.right * x.1
    (u', x.2 + padicSolenoidHom p
      (((u'⁻¹.val : ℤ_[p]) : ℚ_[p]) * ((Multiplicative.toAdd g.left : ℚ) : ℚ_[p])))
  one_smul x := Prod.ext
    (by change embedPrimeFreeRat p 1 * x.1 = x.1; rw [map_one, one_mul])
    (by
      change x.2 + padicSolenoidHom p (_ * ((Multiplicative.toAdd (1 : Multiplicative ℚ) : ℚ) :
        ℚ_[p])) = x.2
      rw [toAdd_one, Rat.cast_zero, mul_zero, map_zero, add_zero])
  mul_smul g₁ g₂ x := by
    refine Prod.ext (by
      change embedPrimeFreeRat p (g₁.right * g₂.right) * x.1 =
        embedPrimeFreeRat p g₁.right * (embedPrimeFreeRat p g₂.right * x.1)
      rw [map_mul, mul_assoc]) ?_
    let ρ := embedPrimeFreeRat p
    have hu_inv : ∀ u : PadicUnitSpace p, ((u⁻¹.val : ℤ_[p]) : ℚ_[p]) * (u.val : ℚ_[p]) = 1 :=
      fun u ↦ by
        have h : ((u.inv * u.val : ℤ_[p]) : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) :=
          congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (mul_comm u.val u.inv ▸ u.val_inv)
        rw [PadicInt.coe_mul, PadicInt.coe_one] at h
        exact h
    have hcoeff : ((((ρ (g₁.right * g₂.right) * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) *
        ((g₁.right.1 : ℚ) : ℚ_[p])) = (((ρ g₂.right * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) := by
      have hmul_u : (ρ (g₁.right * g₂.right) * x.1)⁻¹ = (ρ g₂.right * x.1)⁻¹ * (ρ g₁.right)⁻¹ := by
        rw [map_mul, mul_assoc, mul_inv_rev, mul_comm]
      have hval_u : (((ρ (g₁.right * g₂.right) * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) =
          (((ρ g₂.right * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) *
            (((ρ g₁.right)⁻¹.val : ℤ_[p]) : ℚ_[p]) := by
        rw [hmul_u, PadicUnitSpace.val_mul, PadicInt.coe_mul]
      rw [hval_u, ← coe_val_embedPrimeFreeRat g₁.right, mul_assoc, hu_inv (ρ g₁.right), mul_one]
    change x.2 + padicSolenoidHom p ((((ρ (g₁.right * g₂.right) * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) *
        (((Multiplicative.toAdd g₁.left + (g₁.right.1 : ℚ) * Multiplicative.toAdd g₂.left : ℚ) :
          ℚ_[p]))) =
      x.2 + padicSolenoidHom p ((((ρ g₂.right * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) *
        ((Multiplicative.toAdd g₂.left : ℚ) : ℚ_[p])) +
        padicSolenoidHom p ((((ρ g₁.right * (ρ g₂.right * x.1))⁻¹.val : ℤ_[p]) : ℚ_[p]) *
          ((Multiplicative.toAdd g₁.left : ℚ) : ℚ_[p]))
    rw [Rat.cast_add, Rat.cast_mul, mul_add, map_add, ← mul_assoc (a := _), hcoeff,
      add_assoc, add_comm (padicSolenoidHom p _), ← mul_assoc (ρ g₁.right),
      ← map_mul ρ g₁.right g₂.right]

/-- First coordinate of the `ExampleG1 p`-action on `ExampleG1Space p`. -/
@[simp, grind =] theorem exampleG1Space_smul_fst {p : ℕ} [Fact p.Prime]
    (g : ExampleG1 p) (x : ExampleG1Space p) :
    (g • x).1 = embedPrimeFreeRat p g.right * x.1 := by rfl

/-- Second coordinate of the `ExampleG1 p`-action on `ExampleG1Space p`. -/
@[simp, grind =] theorem exampleG1Space_smul_snd {p : ℕ} [Fact p.Prime]
    (g : ExampleG1 p) (x : ExampleG1Space p) :
    (g • x).2 = x.2 + padicSolenoidHom p
      ((((embedPrimeFreeRat p g.right * x.1)⁻¹.val : ℤ_[p]) : ℚ_[p]) *
        ((Multiplicative.toAdd g.left : ℚ) : ℚ_[p])) := by rfl

/-- Continuity of each translation $x \mapsto g \cdot x$ on `ExampleG1Space p`. -/
instance instContinuousConstSMulExampleG1Space (p : ℕ) [Fact p.Prime] :
    ContinuousConstSMul (ExampleG1 p) (ExampleG1Space p) where
  continuous_const_smul g := by
    have hu' : Continuous (fun x : ExampleG1Space p ↦ embedPrimeFreeRat p g.right * x.1) :=
      continuous_const.mul continuous_fst
    have hinv_coe : Continuous (fun u : PadicUnitSpace p ↦ ((u⁻¹.val : ℤ_[p]) : ℚ_[p])) :=
      PadicInt.isOpenEmbedding_coe.continuous.comp
        ((PadicUnitSpace.continuous_val p).comp continuous_inv)
    refine hu'.prodMk (continuous_snd.add ((continuous_padicSolenoidHom p).comp
      ((hinv_coe.comp hu').mul continuous_const)))

/-- The basepoint $(1, 0) \in \mathbb{Z}_p^\times \times \mathbb{T}^{\mathbb{Z}}$ has trivial
stabilizer under $G_1$. -/
theorem hasTrivialStabilizer_exampleG1Space_basePt (p : ℕ) [Fact p.Prime] :
    HasTrivialStabilizer (ExampleG1 p) ((1, 0) : ExampleG1Space p) := by
  rw [hasTrivialStabilizer_iff]; intro g hg heq
  have h1 : embedPrimeFreeRat p g.right * 1 = 1 := by
    simpa only [exampleG1Space_smul_fst] using congrArg Prod.fst heq
  have hr : g.right = 1 :=
    embedPrimeFreeRat_injective p ((mul_one _).symm.trans (h1.trans (map_one _).symm))
  have h2 : padicSolenoidHom p
      ((((embedPrimeFreeRat p g.right * 1)⁻¹.val : ℤ_[p]) : ℚ_[p]) *
        ((Multiplicative.toAdd g.left : ℚ) : ℚ_[p])) = 0 := by
    simpa only [exampleG1Space_smul_snd, zero_add] using congrArg Prod.snd heq
  rw [hr, map_one, mul_one, inv_one, PadicUnitSpace.val_one, PadicInt.coe_one, one_mul] at h2
  have hq : g.left = 1 :=
    Multiplicative.toAdd.injective (Rat.cast_injective
      ((padicSolenoidHom_injective p) (h2.trans (map_zero _).symm)))
  exact hg (SemidirectProduct.ext hq hr)

/-- The action of $G_1$ on `ExampleG1Space p` is effective. -/
theorem isEffectiveAction_exampleG1Space (p : ℕ) [Fact p.Prime] :
    IsEffectiveAction (ExampleG1 p) (ExampleG1Space p) :=
  isEffectiveAction_iff.mpr fun g hg ↦
    ⟨(1, 0), hasTrivialStabilizer_iff.mp (hasTrivialStabilizer_exampleG1Space_basePt p) g hg⟩

/-- The action of $G_1$ on `ExampleG1Space p` is distal. -/
theorem isDistal_exampleG1Space (p : ℕ) [Fact p.Prime] :
    MulAction.IsDistal (ExampleG1 p) (ExampleG1Space p) := by
  rw [MulAction.isDistal_iff]; intro x y hprox
  obtain ⟨z, hz⟩ := MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp hprox
  let diff₁ : ExampleG1Space p × ExampleG1Space p → PadicUnitSpace p := fun q ↦ q.1.1⁻¹ * q.2.1
  have hdiff₁_cont : Continuous diff₁ :=
    (continuous_fst.comp continuous_fst).inv.mul (continuous_fst.comp continuous_snd)
  have hdiff₁_orb : MulAction.orbit (ExampleG1 p) (x, y) ⊆ {q | diff₁ q = x.1⁻¹ * y.1} := by
    rintro _ ⟨g, rfl⟩
    change (g • x).1⁻¹ * (g • y).1 = x.1⁻¹ * y.1
    rw [exampleG1Space_smul_fst, exampleG1Space_smul_fst]
    group
  have hx1_eq : x.1 = y.1 := inv_mul_eq_one.mp <| by
    have h := closure_minimal hdiff₁_orb (isClosed_eq hdiff₁_cont continuous_const) hz
    simpa [diff₁] using h.symm
  let diff₂ : ExampleG1Space p × ExampleG1Space p → (ℤ → UnitAddCircle) := fun q ↦ q.1.2 - q.2.2
  have hdiff₂_cont : Continuous diff₂ :=
    (continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)
  have hdiff₂_orb : MulAction.orbit (ExampleG1 p) (x, y) ⊆ {q | diff₂ q = x.2 - y.2} := by
    rintro _ ⟨g, rfl⟩
    simp only [Set.mem_ofPred_eq, diff₂, Prod.smul_fst, Prod.smul_snd, exampleG1Space_smul_snd,
      hx1_eq, add_sub_add_right_eq_sub]
  have hx2_eq : x.2 = y.2 := sub_eq_zero.mp <| by
    have h := closure_minimal hdiff₂_orb (isClosed_eq hdiff₂_cont continuous_const) hz
    simpa [diff₂] using h.symm
  exact Prod.ext hx1_eq hx2_eq

/-- **Denseness of distal points for $G_1$**: for every prime $p$, the set of distal points in
$(2^{G_1}, G_1)$ is dense. -/
theorem dense_isDistalPoint_exampleG1 (p : ℕ) [Fact p.Prime] :
    Dense {x : BernoulliShift (ExampleG1 p) | IsDistalPoint (ExampleG1 p) x} := by
  have _ : MulAction.IsDistal (ExampleG1 p) (ExampleG1Space p) := isDistal_exampleG1Space p
  let x₀ : ExampleG1Space p := (1, 0)
  have hx₀_dist : IsDistalPoint (ExampleG1 p) x₀ :=
    (isAbsolutelyDistalPoint_iff_isDistalPt.mpr (MulAction.IsDistal.isDistalPt x₀)).isDistalPoint
  let Y : SubMulAction (ExampleG1 p) (ExampleG1Space p) :=
    { carrier := closure (MulAction.orbit (ExampleG1 p) x₀)
      smul_mem' g y hy := by
        refine closure_mono ?_
          (image_closure_subset_closure_image (continuous_const_smul g) ⟨y, hy, rfl⟩)
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨g * m, mul_smul g m x₀⟩ }
  have _ : CompactSpace Y := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have _ : MetrizableSpace Y := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let y₀ : Y := ⟨x₀, subset_closure (MulAction.mem_orbit_self x₀)⟩
  have hdenseY : Dense (MulAction.orbit (ExampleG1 p) y₀) :=
    dense_iff_inter_open.mpr fun U hUo ⟨z, hzU⟩ ↦ by
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
      obtain ⟨_, hwW, g, rfl⟩ := mem_closure_iff.mp z.2 W hWo hzU
      exact ⟨g • y₀, hwW, ⟨g, rfl⟩⟩
  have hy₀_dist : IsDistalPoint (ExampleG1 p) y₀ := isDistalPoint_iff.mpr fun z _ hprox ↦
    Subtype.ext (isDistalPoint_iff.mp hx₀_dist z.1 z.2
      (hprox.map_of_uniformContinuous uniformContinuous_subtype_val (fun _ _ ↦ rfl)))
  have hpdY : IsPointDistalAction (ExampleG1 p) Y :=
    isPointDistalAction_iff.mpr ⟨y₀, hdenseY, hy₀_dist⟩
  have heffY : IsEffectiveAction (ExampleG1 p) Y := isEffectiveAction_iff.mpr fun g hg ↦
    ⟨y₀, fun heq ↦ hasTrivialStabilizer_iff.mp
      (hasTrivialStabilizer_exampleG1Space_basePt p) g hg (congrArg Subtype.val heq)⟩
  exact (dense_isDistalPoint_bernoulliShift_iff (ExampleG1 p)).mpr
    ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, heffY, hpdY⟩

private theorem norm_mul_left_unitary {n : ℕ} {K : Type*} [Group K]
    {π : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n))}
    (hu : ContRepresentation.IsUnitary π) (k : K)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖π k * T‖ = ‖T‖ := by
  have hle : ∀ (k' : K) (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ‖π k' * S‖ ≤ ‖S‖ := fun k' S ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    fun v ↦ by
      change ‖π k' (S v)‖ ≤ ‖S‖ * ‖v‖
      rw [(ContRepresentation.isUnitary_iff_norm_map π).mp hu k' (S v)]
      exact S.le_opNorm v
  refine le_antisymm (hle k T) ?_
  have hinv : π k⁻¹ * (π k * T) = T := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simpa [hinv] using hle k⁻¹ (π k * T)

private theorem norm_mul_right_unitary {n : ℕ} {K : Type*} [Group K]
    {π : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n))}
    (hu : ContRepresentation.IsUnitary π) (k : K)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖T * π k‖ = ‖T‖ := by
  have hle : ∀ (k' : K) (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ‖S * π k'‖ ≤ ‖S‖ := fun k' S ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    fun v ↦ by
      change ‖S (π k' v)‖ ≤ ‖S‖ * ‖v‖
      exact (S.le_opNorm (π k' v)).trans
        (by rw [(ContRepresentation.isUnitary_iff_norm_map π).mp hu k' v])
  refine le_antisymm (hle k T) ?_
  have hinv : (T * π k) * π k⁻¹ = T := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simpa [hinv] using hle k⁻¹ (T * π k)

/-- Every group homomorphism from $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ into a compact
Hausdorff topological group is trivial on the normal subgroup $\mathbb{Q}$. -/
theorem hom_compact_inl_eq_one_exampleG1 (p : ℕ) [Fact p.Prime] {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (φ : ExampleG1 p →* K) (q : Multiplicative ℚ) :
    φ (SemidirectProduct.inl q) = 1 := by
  suffices h1 : ∀ r : ℚ, φ (SemidirectProduct.inl (Multiplicative.ofAdd r)) = 1 by
    simpa using h1 (Multiplicative.toAdd q)
  intro r₀; by_contra hr₀_ne
  obtain ⟨f, hf, hne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ)
    (φ (SemidirectProduct.inl (Multiplicative.ofAdd r₀))) 1 hr₀_ne
  obtain ⟨n, π, hπ, hu, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  let E := EuclideanSpace ℂ (Fin n)
  let ψ : ExampleG1 p →* (E →L[ℂ] E) := π.toMonoidHom.comp φ
  have hψ_apply : ∀ g : ExampleG1 p, ψ g = π (φ g) := fun _ ↦ rfl
  have hψ_r₀ : ψ (SemidirectProduct.inl (Multiplicative.ofAdd r₀)) ≠ 1 := fun h1 ↦ hne (by
    rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply,
      ← hψ_apply, h1, map_one])
  let ι : ℚ → ExampleG1 p := fun q ↦ SemidirectProduct.inl (Multiplicative.ofAdd q)
  have hι_add : ∀ a b : ℚ, ι (a + b) = ι a * ι b := fun a b ↦ by
    simp [ι, ofAdd_add, ← map_mul]
  have hι_nat_mul : ∀ (m : ℕ) (q : ℚ), ψ (ι ((m : ℚ) * q)) = (ψ (ι q)) ^ m := fun m q ↦ by
    induction m with
    | zero => simp [ι]
    | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hι_add, map_mul, ih, pow_succ]
  have hconj_norm : ∀ (u : PrimeFreeRat p) (q : ℚ),
      ‖ψ (ι ((u.1 : ℚ) * q)) - 1‖ = ‖ψ (ι q) - 1‖ := fun u q ↦ by
    have hconj : ι ((u.1 : ℚ) * q) =
        SemidirectProduct.inr u * ι q * (SemidirectProduct.inr u)⁻¹ := by
      rw [← map_inv]
      exact SemidirectProduct.inl_aut u (Multiplicative.ofAdd q)
    have hsub : ψ (ι ((u.1 : ℚ) * q)) - 1 =
        π (φ (SemidirectProduct.inr u)) * (ψ (ι q) - 1) *
          π (φ (SemidirectProduct.inr u)⁻¹) := by
      have hinv1 : π (φ (SemidirectProduct.inr u)) * π (φ (SemidirectProduct.inr u)⁻¹) = 1 := by
        rw [← map_mul π, ← map_mul φ, mul_inv_cancel, map_one, map_one]
      rw [hconj, map_mul, map_mul]
      simp only [hψ_apply]
      rw [mul_sub, sub_mul, mul_one, hinv1]
    rw [hsub, norm_mul_right_unitary hu, norm_mul_left_unitary hu]
  let y : ℕ → (E →L[ℂ] E) := fun t ↦ ψ (ι (r₀ / (p : ℚ) ^ t))
  have hy_mem : ∀ t : ℕ, y t ∈ Set.range π := fun t ↦ ⟨φ (ι (r₀ / (p : ℚ) ^ t)), rfl⟩
  have hy_diff : ∀ {s t : ℕ}, s < t → ‖y t - y s‖ = ‖y t - 1‖ := fun {s t} hst ↦ by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    let m : ℤ := 1 - (p : ℤ) ^ (t - s)
    have hm_ndvd : ¬ (p : ℤ) ∣ m := fun hdvd ↦ hp_int.not_dvd_one <| by
      have hpow_dvd : (p : ℤ) ∣ (p : ℤ) ^ (t - s) := dvd_pow_self (p : ℤ) (by omega)
      have hsum := dvd_add hdvd hpow_dvd
      simpa [m] using hsum
    have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hm_ndvd (h0 ▸ dvd_zero _)
    let u : PrimeFreeRat p := ⟨Units.mk0 (m : ℚ) hm_ne, m, 1, hm_ndvd, hp_int.not_dvd_one, by simp⟩
    have hdiff_q : r₀ / (p : ℚ) ^ t - r₀ / (p : ℚ) ^ s = (u.1 : ℚ) * (r₀ / (p : ℚ) ^ t) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hts : (p : ℚ) ^ t = (p : ℚ) ^ (t - s) * (p : ℚ) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hst.le]
      change r₀ / (p : ℚ) ^ t - r₀ / (p : ℚ) ^ s = (m : ℚ) * (r₀ / (p : ℚ) ^ t)
      dsimp [m]; push_cast; field_simp [pow_ne_zero _ hp0]
      rw [hts]; ring
    have hy_mul : y t - y s = (ψ (ι (r₀ / (p : ℚ) ^ t - r₀ / (p : ℚ) ^ s)) - 1) * y s := by
      rw [sub_mul, one_mul, ← map_mul ψ, ← hι_add, sub_add_cancel]
    have hys : y s = π (φ (ι (r₀ / (p : ℚ) ^ s))) := rfl
    rw [hy_mul, hys, norm_mul_right_unitary hu, hdiff_q, hconj_norm u]
  obtain ⟨_, -, α, hα_mono, hα_lim⟩ := (isCompact_range hπ).tendsto_subseq hy_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hα_lim.cauchySeq (1 / 8) (by norm_num)
  have hlt : α N < α (N + 1) := hα_mono (Nat.lt_succ_self N)
  let t : ℕ := α (N + 1)
  have hδ_lt : ‖y t - 1‖ < 1 / 8 := by
    rw [← hy_diff hlt, ← dist_eq_norm, dist_comm]
    exact hN N le_rfl (N + 1) (Nat.le_succ N)
  let c : ℕ := if p = 2 then 3 else 2
  have hc_ndvd : ¬ (p : ℤ) ∣ (c : ℤ) := by
    by_cases hp2 : p = 2
    · subst hp2; dsimp [c]; decide
    · dsimp [c]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
      intro hdvd
      have hp_dvd2 : p ∣ 2 := Int.ofNat_dvd.mp hdvd
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by positivity) hp_dvd2
      have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact hp2 (le_antisymm hp_le2 hp_ge2)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hc_ne : (c : ℚ) ≠ 0 := by dsimp [c]; split_ifs <;> norm_num
  let uc : PrimeFreeRat p :=
    ⟨Units.mk0 (c : ℚ) hc_ne, c, 1, hc_ndvd, hp_int.not_dvd_one, by simp⟩
  have hyc_norm : ‖(y t) ^ c - 1‖ = ‖y t - 1‖ := by
    rw [← hι_nat_mul c (r₀ / (p : ℚ) ^ t)]; exact hconj_norm uc _
  let X : E →L[ℂ] E := y t - 1
  have hy_X : y t = 1 + X := (add_sub_cancel 1 (y t)).symm
  have hX_zero : ‖X‖ = 0 := by
    have hX_nonneg : 0 ≤ ‖X‖ := norm_nonneg X
    have hX_lt : ‖X‖ < 1 / 8 := hδ_lt
    have hX2 : ‖X ^ 2‖ ≤ ‖X‖ ^ 2 := norm_pow_le' X (by positivity)
    have hX3 : ‖X ^ 3‖ ≤ ‖X‖ ^ 3 := norm_pow_le' X (by positivity)
    by_cases hp2 : p = 2
    · have hc3 : c = 3 := by simp [c, hp2]
      rw [hc3, hy_X] at hyc_norm
      have hexp : (3 : ℝ) • X = ((1 + X) ^ 3 - 1) - (3 : ℝ) • X ^ 2 - X ^ 3 := by
        symm
        calc ((1 + X) ^ 3 - 1) - (3 : ℝ) • X ^ 2 - X ^ 3
            = (1 + X) * (1 + X) * (1 + X) - 1 - (3 : ℝ) • (X * X) - X * X * X := by
              simp only [pow_succ, pow_zero, one_mul]
          _ = X + X + X := by
              simp only [add_mul, mul_add, one_mul, mul_one]
              rw [show (3 : ℝ) • (X * X) = X * X + X * X + X * X by module]
              abel
          _ = (3 : ℝ) • X := by module
      have h3X : 3 * ‖X‖ ≤ ‖X‖ + 3 * ‖X‖ ^ 2 + ‖X‖ ^ 3 := by
        have hlhs : ‖(3 : ℝ) • X‖ = 3 * ‖X‖ := by rw [norm_smul]; norm_num
        have htri1 := norm_sub_le (((1 + X) ^ 3 - 1) - (3 : ℝ) • X ^ 2) (X ^ 3)
        have htri2 := norm_sub_le ((1 + X) ^ 3 - 1) ((3 : ℝ) • X ^ 2)
        have h3X2 : ‖(3 : ℝ) • X ^ 2‖ ≤ 3 * ‖X‖ ^ 2 := by
          rw [norm_smul]; norm_num; exact hX2
        rw [← hexp, hlhs] at htri1
        have hnorm_X : ‖1 + X - 1‖ = ‖X‖ := by rw [add_sub_cancel_left]
        rw [hyc_norm, hnorm_X] at htri2
        linarith
      nlinarith [sq_nonneg ‖X‖]
    · have hc2 : c = 2 := by simp [c, hp2]
      rw [hc2, hy_X] at hyc_norm
      have hexp : (2 : ℝ) • X = ((1 + X) ^ 2 - 1) - X ^ 2 := by
        symm
        calc ((1 + X) ^ 2 - 1) - X ^ 2
            = (1 + X) * (1 + X) - 1 - X * X := by simp only [pow_succ, pow_zero, one_mul]
          _ = X + X := by simp only [add_mul, mul_add, one_mul, mul_one]; abel
          _ = (2 : ℝ) • X := by module
      have h2X : 2 * ‖X‖ ≤ ‖X‖ + ‖X‖ ^ 2 := by
        have hlhs : ‖(2 : ℝ) • X‖ = 2 * ‖X‖ := by rw [norm_smul]; norm_num
        have htri := norm_sub_le ((1 + X) ^ 2 - 1) (X ^ 2)
        have hnorm_X : ‖1 + X - 1‖ = ‖X‖ := by rw [add_sub_cancel_left]
        rw [← hexp, hlhs] at htri
        rw [hyc_norm, hnorm_X] at htri
        linarith
      nlinarith
  have hyt_one : y t = 1 := sub_eq_zero.mp (norm_eq_zero.mp hX_zero)
  have hpow_r₀ : ((p ^ t : ℕ) : ℚ) * (r₀ / (p : ℚ) ^ t) = r₀ := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    push_cast; field_simp [pow_ne_zero t hp0]
  have hψ1 : ψ (ι r₀) = 1 := by
    rw [← hpow_r₀, hι_nat_mul (p ^ t), show ψ (ι (r₀ / (p : ℚ) ^ t)) = y t from rfl,
      hyt_one, one_pow]
  exact hψ_r₀ hψ1

/-- **Non-MAP property of $G_1$**: for every prime $p$, the discrete group
$G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(p)}^\times$ is not maximally almost periodic. -/
theorem not_isMAP_exampleG1 (p : ℕ) [Fact p.Prime] : ¬ IsMAP (ExampleG1 p) := by
  intro hmap
  have hg_ne : (SemidirectProduct.inl (Multiplicative.ofAdd 1) : ExampleG1 p) ≠ 1 := fun h ↦
    one_ne_zero (congrArg (fun g : ExampleG1 p ↦ Multiplicative.toAdd g.left) h)
  obtain ⟨K, iG, iT, iTG, iC, iT2, φ, -, hφne⟩ := isMAP_iff_forall_ne_one.mp hmap _ hg_ne
  let _ := iG; let _ := iT
  exact hφne (hom_compact_inl_eq_one_exampleG1 p φ (Multiplicative.ofAdd 1))

/-! ### 4. Point-Distal Radical and Non-Denseness of Distal Points for $G_2$ -/

/-- The normal subgroup $\mathbb{Q} \trianglelefteq G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$,
defined as the kernel of the right projection $G_2 \to \mathbb{Q}^\times$. -/
def normalQ : Subgroup ExampleG2 :=
  (SemidirectProduct.rightHom : ExampleG2 →* ℚˣ).ker

/-- Normality of `normalQ` in `ExampleG2`. -/
instance instNormalNormalQ : normalQ.Normal := MonoidHom.normal_ker _

/-- Membership in `normalQ` holds if and only if the $\mathbb{Q}^\times$-component is $1$. -/
@[simp, grind =] theorem mem_normalQ_iff {g : ExampleG2} : g ∈ normalQ ↔ g.right = 1 := by rfl

/-- The normal subgroup `normalQ` is nontrivial (`normalQ ≠ ⊥`). -/
theorem normalQ_ne_bot : normalQ ≠ ⊥ := by
  intro hbot
  have hmem : SemidirectProduct.inl (Multiplicative.ofAdd 1) ∈ normalQ := by simp
  rw [hbot, Subgroup.mem_bot] at hmem
  exact one_ne_zero (congrArg (fun g : ExampleG2 ↦ Multiplicative.toAdd g.left) hmem)

private theorem norm_toEuclideanCLM_unitary {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) V.1 x‖ = ‖x‖ :=
  (Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) V.1,
      Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) V.2⟩).norm_map x

private theorem norm_mul_left_toEuclideanCLM {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) V.1 * T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
    rw [mul_apply_eq_comp, norm_toEuclideanCLM_unitary V]
    exact T.le_opNorm x

private theorem norm_zpow_sub_one_le_unitary {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (m : ℤ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((U ^ m).1) - 1‖ ≤
      (m.natAbs : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U.1 - 1‖ := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hnat : ∀ d : ℕ, ‖e ((U ^ d).1) - 1‖ ≤ (d : ℝ) * ‖e U.1 - 1‖ := fun d ↦ by
    induction d with
    | zero => simp [e]
    | succ k ih =>
      have hsplit : e ((U ^ (k + 1)).1) - 1 =
          e U.1 * (e ((U ^ k).1) - 1) + (e U.1 - 1) := by
        rw [pow_succ', Submonoid.coe_mul, map_mul, mul_sub, mul_one]; abel
      have htri : ‖e ((U ^ (k + 1)).1) - 1‖ ≤
          ‖e U.1 * (e ((U ^ k).1) - 1)‖ + ‖e U.1 - 1‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have hmul : ‖e U.1 * (e ((U ^ k).1) - 1)‖ ≤ ‖e ((U ^ k).1) - 1‖ :=
        norm_mul_left_toEuclideanCLM U (e ((U ^ k).1) - 1)
      have hstep : ‖e ((U ^ (k + 1)).1) - 1‖ ≤ ‖e ((U ^ k).1) - 1‖ + ‖e U.1 - 1‖ :=
        htri.trans (add_le_add hmul le_rfl)
      have hcast : ((k + 1 : ℕ) : ℝ) * ‖e U.1 - 1‖ = (k : ℝ) * ‖e U.1 - 1‖ + ‖e U.1 - 1‖ := by
        push_cast; ring
      rw [hcast]
      exact hstep.trans (add_le_add ih le_rfl)
  cases m with
  | ofNat d => simpa using hnat d
  | negSucc d =>
    have hsplit : e ((U ^ Int.negSucc d).1) - 1 =
        -(e ((U ^ Int.negSucc d).1) * (e ((U ^ (d + 1)).1) - 1)) := by
      rw [mul_sub, mul_one, ← map_mul, ← Submonoid.coe_mul]
      have hmul1 : U ^ Int.negSucc d * U ^ (d + 1) = 1 := by
        rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast, inv_mul_cancel]
      rw [hmul1, OneMemClass.coe_one, map_one, neg_sub]
    rw [hsplit, norm_neg]
    exact (norm_mul_left_toEuclideanCLM (U ^ Int.negSucc d) _).trans
      (by simpa [Int.natAbs_negSucc] using hnat (d + 1))

/-- Every $G_2$-point-distal homomorphism on `normalQ` is trivial, so the point-distal kernel of
`normalQ` in `ExampleG2` equals `normalQ`. -/
theorem pointDistalKernel_normalQ_eq : pointDistalKernel ExampleG2 normalQ = normalQ := by
  refine le_antisymm (pointDistalKernel_le ExampleG2 normalQ) fun g hg ↦ ?_
  refine mem_pointDistalKernel_iff_unitaryGroup.mpr ⟨hg, fun n φ hφ ↦ ?_⟩
  suffices hφ1 : φ = 1 by rw [hφ1]; rfl
  let U_n := Matrix.unitaryGroup (Fin n) ℂ
  have h1_cl : (1 : HomSpace normalQ U_n) ∈ closure (MulAction.orbit ExampleG2 φ) := by
    rw [mem_closure_iff_nhds]; intro W hW
    rw [HomSpace.isInducing_coe.nhds_eq_comap] at hW
    obtain ⟨W', hW', hWW'⟩ := Filter.mem_comap.mp hW
    rw [nhds_pi] at hW'
    obtain ⟨I, hI_fin, Uf, hUf_nhds, hUf_sub⟩ := Filter.mem_pi.mp hW'
    let F : Finset normalQ := hI_fin.toFinset
    let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    have hex_ε : ∀ h : F, ∃ ε : ℝ, 0 < ε ∧
        ∀ B : U_n, ‖e B.1 - 1‖ < ε → B ∈ Uf h.1 := fun h ↦ by
      have he_cont : Continuous (fun X : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) ↦
          e.symm X) := Matrix.continuous_toEuclideanCLM_symm
      have hsub_nhds : Uf h.1 ∈ 𝓝 (1 : U_n) := hUf_nhds h.1
      rw [nhds_subtype_eq_comap] at hsub_nhds
      obtain ⟨V, hV1, hVUf⟩ := Filter.mem_comap.mp hsub_nhds
      have hV1' : V ∈ 𝓝 (e.symm (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
        simpa only [map_one, OneMemClass.coe_one] using hV1
      have hpre : e.symm ⁻¹' V ∈ 𝓝 (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
        he_cont.continuousAt.preimage_mem_nhds hV1'
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨ε, hε, fun B hB ↦ hVUf ?_⟩
      change B.1 ∈ V
      rw [← StarAlgEquiv.symm_apply_apply e B.1]
      exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hB)
    choose εf hεf_pos hεf_mem using hex_ε
    have hex_pos : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ h : F, ε₀ ≤ εf h := by
      rcases isEmpty_or_nonempty F with hE | hNE
      · exact ⟨1, zero_lt_one, fun h ↦ hE.elim h⟩
      · obtain ⟨h_min, -, hh_min⟩ := Finset.exists_min_image Finset.univ εf Finset.univ_nonempty
        exact ⟨εf h_min, hεf_pos h_min, fun h ↦ hh_min h (Finset.mem_univ h)⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := hex_pos
    let qOf : normalQ → ℚ := fun h ↦ Multiplicative.toAdd h.1.left
    have hqOf_eq : ∀ h : normalQ, h.1 = SemidirectProduct.inl (Multiplicative.ofAdd (qOf h)) :=
      fun h ↦ SemidirectProduct.ext rfl (mem_normalQ_iff.mp h.2)
    let D : ℕ := ∏ h ∈ F, (qOf h).den
    have hD_pos : 0 < D := Finset.prod_pos fun h _ ↦ Rat.den_pos (qOf h)
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hD_int : ∀ h ∈ F, ∃ m : ℤ, qOf h = (m : ℚ) / (D : ℚ) := fun h hhF ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x : normalQ ↦ (qOf x).den) hhF
      refine ⟨(qOf h).num * (k : ℤ), ?_⟩
      rw [eq_div_iff hD_ne]; change qOf h * (D : ℚ) = _
      rw [show D = (qOf h).den * k from hk]; push_cast
      calc qOf h * ((qOf h).den * (k : ℚ)) = (qOf h * (qOf h).den) * (k : ℚ) := by ring
        _ = (qOf h).num * (k : ℚ) := by rw [Rat.mul_den_eq_num]
    let ιN : ℚ → normalQ := fun r ↦ ⟨SemidirectProduct.inl (Multiplicative.ofAdd r), by simp⟩
    have hιN_zpow : ∀ (m : ℤ) (r : ℚ), φ (ιN ((m : ℚ) * r)) = (φ (ιN r)) ^ m := by
      have hnat : ∀ (d : ℕ) (r : ℚ), φ (ιN ((d : ℚ) * r)) = (φ (ιN r)) ^ d := fun d r ↦ by
        induction d with
        | zero =>
          rw [Nat.cast_zero, zero_mul, pow_zero]
          exact map_one φ
        | succ d ih =>
          have hmul_ι : ιN (((d + 1 : ℕ) : ℚ) * r) = ιN ((d : ℚ) * r) * ιN r :=
            Subtype.ext (by simp [ιN, Nat.cast_succ, add_mul, one_mul, ofAdd_add, ← map_mul])
          rw [hmul_ι, map_mul, ih, pow_succ]
      intro m r; cases m with
      | ofNat d => simpa using hnat d r
      | negSucc d =>
        have hinv_ι : ιN ((Int.negSucc d : ℚ) * r) = (ιN (((d + 1 : ℕ) : ℚ) * r))⁻¹ := by
          refine Subtype.ext ?_
          change SemidirectProduct.inl (Multiplicative.ofAdd ((Int.negSucc d : ℚ) * r)) =
            (SemidirectProduct.inl (Multiplicative.ofAdd (((d + 1 : ℕ) : ℚ) * r)))⁻¹
          rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
            neg_mul, ofAdd_neg, map_inv, Nat.cast_add, Nat.cast_one]
        rw [hinv_ι, map_inv, hnat (d + 1) r, Int.negSucc_eq, zpow_neg]
        change (φ (ιN r) ^ (d + 1))⁻¹ = (φ (ιN r) ^ ((d : ℤ) + 1))⁻¹
        rw [show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) from by omega, zpow_natCast]
    let A : U_n := φ (ιN (1 / (D : ℚ)))
    let M : ℕ := 1 + ∑ h ∈ F, ((qOf h).num * (D / (qOf h).den : ℕ)).natAbs
    have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by dsimp [M]; omega : 0 < M)
    have heA_cont : Continuous (fun B : U_n ↦ e B.1) :=
      LinearMap.continuous_of_finiteDimensional
        (e.toAlgEquiv.toLinearEquiv.toLinearMap) |>.comp continuous_subtype_val
    obtain ⟨_, -, α, hα_mono, hα_lim⟩ :=
      (isCompact_univ.image heA_cont).tendsto_subseq fun t : ℕ ↦
        ⟨A ^ t, Set.mem_univ _, rfl⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hα_lim.cauchySeq (ε₀ / M) (div_pos hε₀_pos hM_pos)
    have hlt : α N < α (N + 1) := hα_mono (Nat.lt_succ_self N)
    let k : ℕ := α (N + 1) - α N
    have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
    have hk_norm : ‖e ((A ^ k).1) - 1‖ < ε₀ / M := by
      have hclose : ‖e ((A ^ α (N + 1)).1) - e ((A ^ α N).1)‖ < ε₀ / M := by
        rw [← dist_eq_norm, dist_comm]; exact hN N le_rfl (N + 1) (Nat.le_succ N)
      have hpow_split : A ^ α (N + 1) = A ^ k * A ^ α N := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      have hsub_mul : e ((A ^ α (N + 1)).1) - e ((A ^ α N).1) =
          (e ((A ^ k).1) - 1) * e ((A ^ α N).1) := by
        rw [hpow_split, Submonoid.coe_mul, map_mul, sub_mul, one_mul]
      have hiso_right : ∀ T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
          ‖T‖ ≤ ‖T * e ((A ^ α N).1)‖ := fun T ↦
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
          have hinv_x : e ((A ^ α N).1) (e (((A ^ α N)⁻¹).1) x) = x := by
            change (e ((A ^ α N).1) * e (((A ^ α N)⁻¹).1)) x = x
            rw [← map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, map_one]; rfl
          calc ‖T x‖ = ‖(T * e ((A ^ α N).1)) (e (((A ^ α N)⁻¹).1) x)‖ := by
                rw [mul_apply_eq_comp, hinv_x]
            _ ≤ ‖T * e ((A ^ α N).1)‖ * ‖e (((A ^ α N)⁻¹).1) x‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖T * e ((A ^ α N).1)‖ * ‖x‖ := by rw [norm_toEuclideanCLM_unitary]
      exact (hiso_right (e ((A ^ k).1) - 1)).trans_lt (hsub_mul ▸ hclose)
    let rk : ℚˣ := Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr hk_pos.ne')
    let gk : ExampleG2 := SemidirectProduct.inr rk⁻¹
    refine ⟨gk • φ, hWW' (hUf_sub fun h hhI ↦ ?_), ⟨gk, rfl⟩⟩
    have hhF : h ∈ F := hI_fin.mem_toFinset.mpr hhI
    obtain ⟨m, hm_eq⟩ := hD_int h hhF
    have hm_bound : (m.natAbs : ℝ) < M := by
      obtain ⟨c_div, hc_div⟩ := Finset.dvd_prod_of_mem (fun x : normalQ ↦ (qOf x).den) hhF
      have hcd : c_div = D / (qOf h).den :=
        (Nat.div_eq_of_eq_mul_left (Rat.den_pos _) (mul_comm (qOf h).den c_div ▸ hc_div)).symm
      have hm_val : m = (qOf h).num * (D / (qOf h).den : ℕ) := by
        have h1 : (m : ℚ) = qOf h * D := ((eq_div_iff hD_ne).mp hm_eq).symm
        have h2 : (m : ℚ) = ((qOf h).num * (c_div : ℤ) : ℤ) := by
          rw [h1, show D = (qOf h).den * c_div from hc_div]; push_cast
          calc qOf h * ((qOf h).den * (c_div : ℚ)) = (qOf h * (qOf h).den) * c_div := by ring
            _ = (qOf h).num * c_div := by rw [Rat.mul_den_eq_num]
        exact_mod_cast (hcd ▸ Int.cast_injective h2)
      have hle_sum : m.natAbs ≤ ∑ x ∈ F, ((qOf x).num * (D / (qOf x).den : ℕ)).natAbs := by
        rw [hm_val]
        exact Finset.single_le_sum (f := fun x : normalQ ↦
          ((qOf x).num * (D / (qOf x).den : ℕ)).natAbs) (fun _ _ ↦ Nat.zero_le _) hhF
      exact_mod_cast Nat.lt_of_le_of_lt hle_sum (by dsimp [M]; omega)
    have hgk_eval : (gk • φ) h = (A ^ k) ^ m := by
      have hconj_h : (⟨gk⁻¹ * h.1 * gk,
          by simpa using instNormalNormalQ.conj_mem h.1 h.2 gk⁻¹⟩ : normalQ) =
          ιN ((m : ℚ) * ((k : ℚ) * (1 / (D : ℚ)))) := by
        refine Subtype.ext ?_
        have hl : gk⁻¹ * h.1 * gk =
            SemidirectProduct.inl (Multiplicative.ofAdd ((k : ℚ) * qOf h)) := by
          rw [hqOf_eq h]
          change (SemidirectProduct.inr rk⁻¹)⁻¹ * _ * SemidirectProduct.inr rk⁻¹ =
            SemidirectProduct.inl (ratMulAut rk (Multiplicative.ofAdd (qOf h)))
          rw [← map_inv SemidirectProduct.inr rk⁻¹, inv_inv,
            SemidirectProduct.inl_aut rk (Multiplicative.ofAdd (qOf h)), map_inv]
        change gk⁻¹ * h.1 * gk = SemidirectProduct.inl (Multiplicative.ofAdd _)
        rw [hl, hm_eq]; congr 2; ring
      rw [HomSpace.smul_apply, hconj_h, hιN_zpow m,
        show (k : ℚ) * (1 / (D : ℚ)) = ((k : ℤ) : ℚ) * (1 / (D : ℚ)) from by norm_cast,
        hιN_zpow (k : ℤ), zpow_natCast]
    refine hεf_mem ⟨h, hhF⟩ _ ?_
    change ‖e ((gk • φ) h).1 - 1‖ < εf ⟨h, hhF⟩
    rw [hgk_eval]
    calc ‖e (((A ^ k) ^ m).1) - 1‖ ≤ (m.natAbs : ℝ) * ‖e ((A ^ k).1) - 1‖ :=
          norm_zpow_sub_one_le_unitary (A ^ k) m
      _ ≤ (m.natAbs : ℝ) * (ε₀ / M) :=
          mul_le_mul_of_nonneg_left hk_norm.le (Nat.cast_nonneg _)
      _ < (M : ℝ) * (ε₀ / M) := by
          rcases eq_or_lt_of_le (Nat.zero_le m.natAbs) with hm0 | hm_pos
          · rw [← hm0, Nat.cast_zero, zero_mul]; exact mul_pos hM_pos (div_pos hε₀_pos hM_pos)
          · exact mul_lt_mul_of_pos_right hm_bound (div_pos hε₀_pos hM_pos)
      _ = ε₀ := mul_div_cancel₀ ε₀ hM_pos.ne'
      _ ≤ εf ⟨h, hhF⟩ := hε₀_le ⟨h, hhF⟩
  have hprox : MulAction.Proximal ExampleG2 φ 1 := by
    rw [MulAction.proximal_iff]; intro V hV
    obtain ⟨U, hU, hU_symm, hUU⟩ := comp_symm_of_uniformity hV
    have hnhds : {ψ : HomSpace normalQ U_n | (1, ψ) ∈ U} ∈ 𝓝 (1 : HomSpace normalQ U_n) :=
      mem_nhds_left 1 hU
    obtain ⟨_, ⟨hmemU, g', rfl⟩⟩ := mem_closure_iff_nhds.mp h1_cl _ hnhds
    refine ⟨g', ?_⟩
    rw [HomSpace.smul_one]
    exact hUU ⟨1, hU_symm hmemU, refl_mem_uniformity hU⟩
  exact (isDistalPoint_iff.mp (isGPointDistalHom_iff.mp hφ) 1 h1_cl hprox).symm

/-- **Point-distal radical of $G_2$**: the point-distal radical of
$G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$ equals its normal subgroup $\mathbb{Q}$ (`normalQ`). -/
theorem pointDistalRadical_exampleG2_eq_normalQ : pointDistalRadical ExampleG2 = normalQ := by
  refine le_antisymm ?_ (le_pointDistalRadical_of_pointDistalKernel_eq pointDistalKernel_normalQ_eq)
  have hrad_le_one : pointDistalRadical ExampleG2 ≤ pointDistalKernel ExampleG2 ⊤ := by
    have h01 : pointDistalSeries ExampleG2 (Order.succ (0 : Ordinal.{0})) ≤
        pointDistalKernel ExampleG2 ⊤ := by
      rw [pointDistalSeries_succ ExampleG2 0]
      exact pointDistalKernel_mono le_top
    have hle_succ : pointDistalRadical ExampleG2 ≤
        pointDistalSeries ExampleG2 (Order.succ (0 : Ordinal.{0})) := by
      rw [pointDistalRadical_def]
      rcases le_or_gt (Order.succ (0 : Ordinal.{0})) (pointDistalStoppingOrdinal ExampleG2) with
        hle | hgt
      · exact pointDistalSeries_antitone ExampleG2 hle
      · have h0 : pointDistalStoppingOrdinal ExampleG2 = 0 := by
          rwa [Order.lt_succ_iff, le_zero_iff] at hgt
        exact (pointDistalStoppingOrdinal_spec ExampleG2).2.1.trans_le (by rw [h0])
    exact hle_succ.trans h01
  refine hrad_le_one.trans fun g hg ↦ by_contra fun hnot ↦ ?_
  have hr_ne : SemidirectProduct.rightHom g ≠ (1 : ℚˣ) := hnot
  have hadd_ne : Additive.ofMul (SemidirectProduct.rightHom g) ≠ 0 := fun h0 ↦
    hr_ne (Additive.ofMul.injective h0)
  obtain ⟨χ, hχ_ne⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hadd_ne
  let Γ := Multiplicative UnitAddCircle
  let ψ_top : ExampleG2 →* Γ := χ.toMultiplicative.comp SemidirectProduct.rightHom
  let φ : HomSpace (⊤ : Subgroup ExampleG2) Γ :=
    ⟨ψ_top.comp (⊤ : Subgroup ExampleG2).subtype⟩
  have hφ_eq1 : φ ⟨g, trivial⟩ = 1 :=
    apply_eq_one_of_mem_pointDistalKernel hg (isGPointDistalHom_top φ)
  have hχ0 : χ (Additive.ofMul (SemidirectProduct.rightHom g)) = 0 :=
    Multiplicative.ofAdd.injective hφ_eq1
  exact hχ_ne hχ0

/-- Nontriviality of the point-distal radical of $G_2$. -/
theorem pointDistalRadical_exampleG2_ne_bot : pointDistalRadical ExampleG2 ≠ ⊥ := by
  rw [pointDistalRadical_exampleG2_eq_normalQ]; exact normalQ_ne_bot

/-- **Non-denseness of distal points for $G_2$**: the set of distal points in $(2^{G_2}, G_2)$ is
not dense. -/
theorem not_dense_isDistalPoint_exampleG2 :
    ¬ Dense {x : BernoulliShift ExampleG2 | IsDistalPoint ExampleG2 x} := fun hdense ↦
  pointDistalRadical_exampleG2_ne_bot (pointDistalRadical_eq_bot_of_dense_isDistalPoint hdense)

/-- **Non-MAP property of $G_2$**: the discrete group $G_2 = \mathbb{Q} \rtimes \mathbb{Q}^\times$
is not maximally almost periodic. -/
theorem not_isMAP_exampleG2 : ¬ IsMAP ExampleG2 := by
  intro hmap
  have hg_ne : (SemidirectProduct.inl (Multiplicative.ofAdd 1) : ExampleG2) ≠ 1 := fun h ↦
    one_ne_zero (congrArg (fun g : ExampleG2 ↦ Multiplicative.toAdd g.left) h)
  obtain ⟨K, iG, iT, iTG, iC, iT2, φ, -, hφne⟩ := isMAP_iff_forall_ne_one.mp hmap _ hg_ne
  let _ := iG; let _ := iT
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hφne (hom_compact_inl_eq_one_exampleG1 2 (φ.comp (embedExampleG1IntoG2 2))
    (Multiplicative.ofAdd 1))

end Papers.arxiv_2607_26446
