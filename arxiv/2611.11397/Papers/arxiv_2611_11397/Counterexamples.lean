module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11397.Examples
public import Papers.arxiv_2611_11397.Rigidity
import Papers.arxiv_2611_11397.RigidityThm

/-!
# Counterexamples to Relaxing the Rigidity Hypotheses (Sections 4.5--4.7)

This module formalizes Sections 4.5--4.7 of Ruyong Feng's
*Inverse problem in difference Galois theory*:
- **§4.5** (`\label{sub_original_9_1}`): Omitting the arithmetic singularity condition or the poles
  of $A^{-1}$: $a(x) = 1 - x^{-2}$, $y(x) = x/(x - 1)$, trivial PV group vs $T_A = \mathbb{G}_m$,
  $\mathcal{P}(A) = \{0, 1, -1\}$, and explicit degree identity $d + \sum_s k_s s = 0$ in
  $\rho(s) = \mathrm{diag}(s, 1)$.
- **§4.6** (`\label{sub_original_9_2}`): Omitting semisimplicity of $A(\infty)$:
  $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $Z = \begin{pmatrix} 1 & x \\ 0 & 1
  \end{pmatrix}$, trivial PV group vs $T_A \simeq \mathbb{G}_a$, and failure of rigidity on
  $v = (x, 1)^{\mathsf{T}}$.
- **§4.7** (`\label{sub_original_9_3}`): Allowing a first-order term at infinity:
  $A(x) = \begin{pmatrix} 1 + x^{-1} + x^{-2} & -x^{-1} \\ x^{-2} & 1 - x^{-1} \end{pmatrix}$,
  $\det A = 1$, $\mathcal{P}(A) = \{0\}$, $A(\infty) = I$, $\sigma(v) = A v$ for $v = (x, 1)^T$,
  and the general two-coefficient resonance identity
  $(d + q) v_d = (M - I) v_{d-1} + \gamma B_1 v_d$.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv
open scoped Matrix TensorProduct

/-! ### Shared Order and Rational-Function Helpers -/

lemma ratFunc_X_sq_sub_one_ne_zero (C : Type*) [Field C] :
    (RatFunc.X : RatFunc C) ^ 2 - 1 ≠ 0 := by
  have hpoly : (Polynomial.X ^ 2 - 1 : Polynomial C) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial C ↦ p.coeff 2) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
    norm_num at hc
  simpa [RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hpoly

lemma ratFunc_X_sub_one_ne_zero (C : Type*) [Field C] :
    (RatFunc.X : RatFunc C) - 1 ≠ 0 := by
  have hpoly : (Polynomial.X - 1 : Polynomial C) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial C ↦ p.coeff 1) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one] at hc
    norm_num at hc
  simpa [RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hpoly

lemma orderAt_C_of_ne_zero {C : Type*} [Field C] (s : C) {c : C} (hc : c ≠ 0) :
    orderAt s (RatFunc.C c) = 0 := by
  have hne : (RatFunc.C c : RatFunc C) ≠ 0 := fun h0 ↦
    hc (RatFunc.C_injective (by simpa using h0))
  rw [orderAt_of_ne_zero s hne, RatFunc.num_C, RatFunc.denom_C,
    Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_eq_zero (by simp)]
  simp

lemma orderAt_one {C : Type*} [Field C] (s : C) : orderAt s (1 : RatFunc C) = 0 := by
  rw [← map_one (RatFunc.C : C →+* RatFunc C)]
  exact orderAt_C_of_ne_zero s one_ne_zero

lemma orderAt_X_sub {C : Type*} [Field C] (s a : C) :
    orderAt s (RatFunc.X - RatFunc.C a) =
      let _ := Classical.decEq C
      if s = a then 1 else 0 := by
  classical
  have heq : (RatFunc.X - RatFunc.C a : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X - Polynomial.C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [heq]
  have hne : (Polynomial.X - Polynomial.C a : Polynomial C) ≠ 0 := Polynomial.X_sub_C_ne_zero a
  rw [orderAt_of_ne_zero s (RatFunc.algebraMap_ne_zero hne), RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap,
    Polynomial.rootMultiplicity_eq_zero (p := (1 : Polynomial C)) (by simp),
    Nat.cast_zero, sub_zero, Polynomial.rootMultiplicity_X_sub_C]
  split_ifs <;> simp

lemma orderAt_inv {C : Type*} [Field C] (s : C) (f : RatFunc C) (hf : f ≠ 0) :
    orderAt s f⁻¹ = -orderAt s f := by
  have h := orderAt_mul s f f⁻¹
  rw [mul_inv_cancel₀ hf, orderAt_one] at h
  have hf_ne : orderAt s f ≠ ⊤ := by
    rw [orderAt_of_ne_zero s hf]
    exact WithTop.coe_ne_top
  have hfinv_ne : orderAt s f⁻¹ ≠ ⊤ := by
    rw [orderAt_of_ne_zero s (inv_ne_zero hf)]
    exact WithTop.coe_ne_top
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hf_ne
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfinv_ne
  rw [← ha, ← hb] at h ⊢
  rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h
  have hba : b = -a := by omega
  rw [hba]
  rfl

lemma orderAt_div {C : Type*} [Field C] (s : C) (f g : RatFunc C)
    (_hf : f ≠ 0) (hg : g ≠ 0) :
    orderAt s (f / g) = orderAt s f - orderAt s g := by
  rw [div_eq_mul_inv, orderAt_mul, orderAt_inv s g hg, sub_eq_add_neg]

lemma hasNoPoleAt_iff_orderAt_nonneg {C : Type*} [Field C] (s : C) (f : RatFunc C) :
    HasNoPoleAt s f ↔ 0 ≤ orderAt s f :=
  (orderAt_nonneg_iff_hasNoPoleAt s f).symm

private lemma self_pv_and_trivial_gal {C : Type*} [Field C] {n : ℕ}
    (A Y : Matrix.GeneralLinearGroup (Fin n) (RatFunc C))
    (hfund : (Y : Matrix (Fin n) (Fin n) (RatFunc C)).map (shiftHom C) =
      (A : Matrix (Fin n) (Fin n) (RatFunc C)) * (Y : Matrix (Fin n) (Fin n) (RatFunc C))) :
    (shiftHom C).IsDifferencePicardVessiotRingFor (shiftHom C)
        (A : Matrix (Fin n) (Fin n) (RatFunc C)) Y ∧
      Subsingleton (RingHom.DifferenceGal (shiftHom C) (shiftHom C)) := by
  have hcomm : ∀ f : RatFunc C,
      shiftHom C (algebraMap (RatFunc C) (RatFunc C) f) =
        algebraMap (RatFunc C) (RatFunc C) (shiftHom C f) := fun _ ↦ rfl
  have hsimple : (shiftHom C).IsSimpleDifferenceRing := by
    rw [RingHom.isSimpleDifferenceRing_iff]
    refine ⟨inferInstance, fun I _ ↦ Ideal.eq_bot_or_top I⟩
  have hfund' : (shiftHom C).IsDifferenceFundamentalMatrix
      ((A : Matrix (Fin n) (Fin n) (RatFunc C)).map
        (algebraMap (RatFunc C) (RatFunc C))) Y := by
    rw [RingHom.isDifferenceFundamentalMatrix_iff]
    simpa [Algebra.algebraMap_self, Matrix.map_id'] using hfund
  have hadjoin : Algebra.adjoin (RatFunc C)
      (Set.range (fun ij : Fin n × Fin n ↦ (Y : Matrix (Fin n) (Fin n) (RatFunc C)) ij.1 ij.2) ∪
        {(↑Y⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)).det}) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact (Algebra.adjoin (RatFunc C)
      (Set.range (fun ij : Fin n × Fin n ↦ (Y : Matrix (Fin n) (Fin n) (RatFunc C)) ij.1 ij.2) ∪
        {(↑Y⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)).det})).algebraMap_mem r
  have hno : RingHom.HasNoNewConstants (shiftHom C) (shiftHom C) := by
    rw [RingHom.hasNoNewConstants_iff]
    intro r hr
    exact ⟨r, hr, rfl⟩
  refine ⟨RingHom.isDifferencePicardVessiotRingFor_iff.mpr
      ⟨hcomm, hsimple, hfund', hadjoin, hno⟩, ⟨fun τ₁ τ₂ ↦ ?_⟩⟩
  ext r
  exact (τ₁.toAlgEquiv.commutes r).trans (τ₂.toAlgEquiv.commutes r).symm

/-! ### §4.5: Omitting Singularity Condition or Poles of $A^{-1}$ (`\label{sub_original_9_1}`) -/

/-- The $1 \times 1$ system $A(x) = (1 - x^{-2}) \in \mathrm{GL}_1(C(x))$ of §4.5. -/
noncomputable def counterexA (C : Type*) [Field C] :
    Matrix.GeneralLinearGroup (Fin 1) (RatFunc C) :=
  ⟨!![((RatFunc.X ^ 2 - 1) / RatFunc.X ^ 2)], !![(RatFunc.X ^ 2 / (RatFunc.X ^ 2 - 1))],
    by
      ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      simp [Matrix.mul_apply]
      field_simp [ratFunc_X_ne_zero C, ratFunc_X_sq_sub_one_ne_zero C],
    by
      ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      simp [Matrix.mul_apply]
      field_simp [ratFunc_X_ne_zero C, ratFunc_X_sq_sub_one_ne_zero C]⟩

/-- The fundamental matrix $Y(x) = (x / (x - 1)) \in \mathrm{GL}_1(C(x))$ for `counterexA`. -/
noncomputable def counterexY (C : Type*) [Field C] :
    Matrix.GeneralLinearGroup (Fin 1) (RatFunc C) :=
  ⟨!![RatFunc.X / (RatFunc.X - 1)], !![(RatFunc.X - 1) / RatFunc.X],
    by
      ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      simp [Matrix.mul_apply]
      field_simp [ratFunc_X_ne_zero C, ratFunc_X_sub_one_ne_zero C],
    by
      ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      simp [Matrix.mul_apply]
      field_simp [ratFunc_X_ne_zero C, ratFunc_X_sub_one_ne_zero C]⟩

theorem counterex_shift_eq (C : Type*) [Field C] :
    (counterexY C : Matrix (Fin 1) (Fin 1) (RatFunc C)).map (shiftHom C) =
      (counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) *
        (counterexY C : Matrix (Fin 1) (Fin 1) (RatFunc C)) := by
  ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
  simp only [counterexY, counterexA, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_div₀,
    map_sub, map_one, shiftHom_X]
  field_simp [ratFunc_X_ne_zero C, ratFunc_X_sub_one_ne_zero C]
  ring

/-- **§4.5** (`\label{sub_original_9_1}`): $(K, \sigma, Y)$ is a difference Picard--Vessiot ring
for $\sigma(Y) = A Y$ with trivial difference Galois group. -/
theorem counterex_isPV_and_trivial_gal (C : Type*) [Field C] :
    (shiftHom C).IsDifferencePicardVessiotRingFor (shiftHom C)
        (counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) (counterexY C) ∧
      Subsingleton (RingHom.DifferenceGal (shiftHom C) (shiftHom C)) :=
  self_pv_and_trivial_gal (counterexA C) (counterexY C) (counterex_shift_eq C)

/-- **§4.5** (`\label{sub_original_9_1}`): `counterexA` has limit $1$ and zero $x^{-1}$-jet at
$\infty$. -/
theorem counterexA_hasZeroFirstJetAtInfty (C : Type*) [Field C] :
    HasZeroFirstJetAtInfty (counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 1 := by
  rw [hasZeroFirstJetAtInfty_iff]
  intro i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
  have hval : ((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0) -
      RatFunc.C ((1 : Matrix (Fin 1) (Fin 1) C) 0 0) =
      RatFunc.C (-1 : C) * (RatFunc.X : RatFunc C)⁻¹ ^ 2 := by
    simp only [counterexA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq, map_one,
      map_neg]
    field_simp [ratFunc_X_ne_zero C]
    ring
  rw [hval]
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hm1 : (-1 : C) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [isOrderMinusTwo_iff, map_mul, map_pow, RatFunc.inftyValuation.C _ hm1,
    inftyValuation_X_inv, one_mul, ← WithZero.coe_pow]
  exact WithZero.coe_le_coe.mpr (by decide)

private lemma orderAt_counterexA_entry {C : Type*} [Field C] (s : C) :
    orderAt s (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0)) =
      orderAt s (RatFunc.X - RatFunc.C (1 : C)) + orderAt s (RatFunc.X - RatFunc.C (-1 : C)) -
        2 • orderAt s (RatFunc.X - RatFunc.C (0 : C)) := by
  have hfac : ((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0) =
      ((RatFunc.X - RatFunc.C (1 : C)) * (RatFunc.X - RatFunc.C (-1 : C))) /
        ((RatFunc.X - RatFunc.C (0 : C)) ^ 2) := by
    simp only [counterexA, Matrix.of_apply, Matrix.cons_val_zero, map_one, map_neg, map_zero,
      sub_neg_eq_add, sub_zero]
    ring
  have hx1 : (RatFunc.X - RatFunc.C (1 : C) : RatFunc C) ≠ 0 := by
    simpa [map_one] using ratFunc_X_sub_one_ne_zero C
  have hxm1 : (RatFunc.X - RatFunc.C (-1 : C) : RatFunc C) ≠ 0 := by
    have hpoly : (Polynomial.X + 1 : Polynomial C) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial C ↦ p.coeff 1) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one] at hc
      norm_num at hc
    simpa [RatFunc.algebraMap_X, map_neg, map_one, sub_neg_eq_add] using
      RatFunc.algebraMap_ne_zero hpoly
  have hnum : (RatFunc.X - RatFunc.C (1 : C)) * (RatFunc.X - RatFunc.C (-1 : C)) ≠ 0 :=
    mul_ne_zero hx1 hxm1
  have hden : (RatFunc.X - RatFunc.C (0 : C)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa using ratFunc_X_ne_zero C)
  rw [hfac, orderAt_div s _ _ hnum hden, orderAt_mul, pow_two, orderAt_mul, two_nsmul]

/-- **§4.5** (`\label{sub_original_9_1}`): $\mathcal{P}(a) = \{0, 1, -1\}$ (accounting for both
$a$ and $a^{-1}$, whereas $a$ alone has a pole only at $0$). -/
theorem counterexA_poleSet_iff (C : Type*) [Field C] (s : C) :
    s ∈ poleSet (counterexA C) ↔ s = 0 ∨ s = 1 ∨ s = -1 := by
  classical
  rw [mem_poleSet_iff]
  have hA00 : orderAt s (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0)) =
      (if s = 1 then (1 : WithTop ℤ) else 0) + (if s = -1 then 1 else 0) -
        2 • (if s = 0 then 1 else 0) := by
    rw [orderAt_counterexA_entry, orderAt_X_sub, orderAt_X_sub, orderAt_X_sub]
  have hne0 : ((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0) ≠ 0 := by
    change ((RatFunc.X : RatFunc C) ^ 2 - 1) / (RatFunc.X : RatFunc C) ^ 2 ≠ 0
    exact div_ne_zero (ratFunc_X_sq_sub_one_ne_zero C) (pow_ne_zero 2 (ratFunc_X_ne_zero C))
  have hinv00 : (↑(counterexA C)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0 =
      (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0))⁻¹ := by
    change ((RatFunc.X : RatFunc C) ^ 2 / ((RatFunc.X : RatFunc C) ^ 2 - 1)) =
      (((RatFunc.X : RatFunc C) ^ 2 - 1) / (RatFunc.X : RatFunc C) ^ 2)⁻¹
    rw [inv_div]
  have hord_inv : orderAt s ((↑(counterexA C)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0) =
      -orderAt s (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0)) := by
    rw [hinv00, orderAt_inv s _ hne0]
  constructor
  · rintro ⟨i, j, h⟩
    rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
    by_contra hnot
    push Not at hnot
    obtain ⟨hs0, hs1, hsm1⟩ := hnot
    rcases h with h | h
    · apply h
      rw [hasNoPoleAt_iff_orderAt_nonneg, hA00]
      simp [hs0, hs1, hsm1]
    · apply h
      rw [hasNoPoleAt_iff_orderAt_nonneg, hord_inv, hA00]
      simp [hs0, hs1, hsm1]
  · intro hs
    refine ⟨0, 0, ?_⟩
    rw [hasNoPoleAt_iff_orderAt_nonneg, hasNoPoleAt_iff_orderAt_nonneg, hord_inv, hA00]
    rcases hs with rfl | rfl | rfl
    · left
      have h01 : (0 : C) ≠ 1 := zero_ne_one
      have h0m1 : (0 : C) ≠ -1 := fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0m1),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      change ¬ ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ)
      rw [WithTop.coe_le_coe]; omega
    · right
      have h10 : (1 : C) ≠ 0 := one_ne_zero
      by_cases h1m1 : (1 : C) = -1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1m1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
        change ¬ ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ)
        rw [WithTop.coe_le_coe]; omega
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1m1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
        change ¬ ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ)
        rw [WithTop.coe_le_coe]; omega
    · right
      have hm10 : (-1 : C) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      by_cases hm11 : (-1 : C) = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm11 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm10)]
        change ¬ ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ)
        rw [WithTop.coe_le_coe]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm11),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm10)]
        change ¬ ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ)
        rw [WithTop.coe_le_coe]; omega

/-- **§4.5** (`\label{sub_original_9_1}`): `counterexA` violates
$1 \notin \mathrm{span}_{\mathbb{Q}} \mathcal{P}(A)$, while $a$ alone has a pole only at $0$. -/
theorem counterexA_one_mem_span_poleSet_and_pole_of_a (C : Type*) [Field C] [CharZero C] :
    (1 : C) ∈ Submodule.span ℚ (poleSet (counterexA C) : Set C) ∧
      (∀ s : C, s ≠ 0 →
        HasNoPoleAt s (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0))) ∧
      ¬ HasNoPoleAt (0 : C) (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0)) := by
  classical
  have h1 : (1 : C) ∈ poleSet (counterexA C) :=
    (counterexA_poleSet_iff C 1).mpr (Or.inr (Or.inl rfl))
  refine ⟨Submodule.subset_span h1, fun s hs0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hasNoPoleAt_iff_orderAt_nonneg, orderAt_counterexA_entry, orderAt_X_sub, orderAt_X_sub,
      orderAt_X_sub]
    simp only [hs0, ↓reduceIte, nsmul_zero, sub_zero]
    split_ifs <;> decide
  · rw [hasNoPoleAt_iff_orderAt_nonneg, orderAt_counterexA_entry, orderAt_X_sub, orderAt_X_sub,
      orderAt_X_sub] at h0
    have h01 : (0 : C) ≠ 1 := zero_ne_one
    have h0m1 : (0 : C) ≠ -1 := fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)
    simp only [h01, h0m1, ↓reduceIte, add_zero] at h0
    exact absurd h0 (by decide)

/-- **§4.5** (`\label{sub_original_9_1}`): In characteristic zero, the coefficient group of
`counterexA` is all of $\mathbb{G}_m = \mathrm{GL}_1$. -/
theorem counterexA_coeffGroup_eq_bot {C : Type u} [Field C] [CharZero C] :
    coeffGroupHopfIdeal (counterexA C) =
      (⊥ : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1)) := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨P, m, hx_eq⟩ := coordinateHopfAlgebra_exists_num_pow_det 1 x
  let Q : Polynomial C := MvPolynomial.aeval (fun _ : Fin 1 × Fin 1 ↦ Polynomial.X) P
  have hQ_eval : ∀ c : C,
      MvPolynomial.eval (fun _ : Fin 1 × Fin 1 ↦ c) P = Q.eval c := fun c ↦ by
    dsimp [Q]
    clear hx_eq
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p ij hp =>
      rcases ij with ⟨i, j⟩
      rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      simp [map_mul, Polynomial.eval_mul, hp]
  have hQ_inf : ∀ k : ℕ, Q.IsRoot (1 - (((k + 2 : ℕ) : C) ^ 2)⁻¹) := by
    intro k
    rw [Polynomial.IsRoot.def]
    let s : C := ((k + 2 : ℕ) : C)
    have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs1 : s ≠ 1 := fun h1 ↦ by
      have : ((k + 2 : ℕ) : C) = ((1 : ℕ) : C) := by simpa [s] using h1
      exact absurd (Nat.cast_injective this) (by omega)
    have hsm1 : s ≠ -1 := fun hm1 ↦ by
      have hsum : ((k + 3 : ℕ) : C) = 0 := by
        calc ((k + 3 : ℕ) : C) = s + 1 := by simp [s]; ring
          _ = 0 := by rw [hm1, neg_add_cancel]
      exact absurd (Nat.cast_eq_zero.mp hsum) (by omega)
    have hns : s ∉ poleSet (counterexA C) := by
      rw [counterexA_poleSet_iff]
      exact fun h ↦ by rcases h with h | h | h <;> contradiction
    have hAs : ∀ i j : Fin 1,
        HasNoPoleAt s (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) i j)) :=
      fun i j ↦ by_contra fun hn ↦ hns ((mem_poleSet_iff (counterexA C) s).mpr ⟨i, j, Or.inl hn⟩)
    have hAinvs : ∀ i j : Fin 1,
        HasNoPoleAt s ((↑(counterexA C)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc C)) i j) :=
      fun i j ↦ by_contra fun hn ↦ hns ((mem_poleSet_iff (counterexA C) s).mpr ⟨i, j, Or.inr hn⟩)
    have hval_s : localEvalHom s
        ⟨((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0),
          mem_localRingAt.mpr (hAs 0 0)⟩ = 1 - (s ^ 2)⁻¹ := by
      have heq : (((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0)) =
          algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2 - 1) /
            algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) := by
        simp only [counterexA, Matrix.of_apply, Matrix.cons_val_zero, map_sub, map_pow,
          RatFunc.algebraMap_X, map_one]
      rw [localEvalHom_eq_div_of_eq s _ _ heq (by simpa using pow_ne_zero 2 hs0)]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      field_simp [hs0]
    have hu_ne : 1 - (s ^ 2)⁻¹ ≠ 0 := by
      intro h0
      have hsq : s ^ 2 = 1 := by
        have h1 : (s ^ 2)⁻¹ = 1 := by linear_combination -h0
        exact inv_eq_one.mp h1
      rcases sq_eq_one_iff.mp hsq with h | h <;> contradiction
    let M : Matrix.GeneralLinearGroup (Fin 1) C :=
      ⟨!![1 - (s ^ 2)⁻¹], !![(1 - (s ^ 2)⁻¹)⁻¹],
        by
          ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
          simp [Matrix.mul_apply, mul_inv_cancel₀ hu_ne],
        by
          ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
          simp [Matrix.mul_apply, inv_mul_cancel₀ hu_ne]⟩
    have hpt := eval_at_localRing_eq_zero_of_mem_coeffGroup (counterexA C) s hAs hAinvs
    have hM_pt : (TauCeti.GeneralLinear.pointsMulEquiv 1).symm M ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) (coeffGroupHopfIdeal (counterexA C))
          (CommAlgCat.of C C) := by
      convert hpt using 2
      ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      rw [Matrix.GeneralLinearGroup.map_apply]
      exact hval_s.symm
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hM_pt
    have hxM := (eval_coordinateHopfAlgebra_eq_zero_iff 1 x P m hx_eq M).mp (hM_pt x hx)
    have hfun : (fun _ : Fin 1 × Fin 1 ↦ 1 - (s ^ 2)⁻¹) =
        (fun ij : Fin 1 × Fin 1 ↦ (M : Matrix (Fin 1) (Fin 1) C) ij.1 ij.2) := by
      ext ⟨i, j⟩; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl; rfl
    change Q.eval (1 - (s ^ 2)⁻¹) = 0
    rw [← hQ_eval (1 - (s ^ 2)⁻¹), hfun, hxM]
  have hinj : Function.Injective (fun k : ℕ ↦ 1 - (((k + 2 : ℕ) : C) ^ 2)⁻¹) := by
    intro a b hab
    have hinv : (((a + 2 : ℕ) : C) ^ 2)⁻¹ = (((b + 2 : ℕ) : C) ^ 2)⁻¹ := by
      linear_combination -hab
    have hsq : ((a + 2 : ℕ) : C) ^ 2 = ((b + 2 : ℕ) : C) ^ 2 := inv_injective hinv
    have hnat : (a + 2) ^ 2 = (b + 2) ^ 2 := by
      apply Nat.cast_injective (R := C)
      rw [Nat.cast_pow, Nat.cast_pow]
      exact hsq
    nlinarith
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
    ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hQ_inf k))
  have hP0 : P = 0 := by
    have hrec : P = Polynomial.aeval (MvPolynomial.X (0, 0)) Q := by
      dsimp [Q]
      clear hx_eq hQ_eval hQ_inf hQ0
      induction P using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
      | mul_X p ij hp =>
        rcases ij with ⟨i, j⟩
        rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
        rw [map_mul, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_X, ← hp]
    rw [hrec, hQ0, map_zero]
  rw [hP0, map_zero, map_zero] at hx_eq
  rw [TauCeti.HopfIdeal.mem_bot]
  have hunit : IsUnit (TauCeti.GeneralLinear.determinantGroupLike C 1 :
      TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) := by
    refine ⟨⟨_, (TauCeti.GeneralLinear.determinantGroupLike C 1)⁻¹.val, ?_, ?_⟩, rfl⟩
    · rw [← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one]
    · rw [← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one]
  exact (hunit.pow m).mul_left_eq_zero.mp hx_eq

/-- **§4.5** (`\label{sub_original_9_1}`): Explicit verification of the degree identity
$d + \sum_s k_s s = 0$ for `counterexA` in $\rho(s) = \mathrm{diag}(s, 1)$ on
$v = (x, x - 1)^{\mathsf{T}}$ with multiplier $x / (x - 1)$ ($d = 1$, $k_0 = 1$, $k_1 = -1$). -/
theorem counterex_rho_degree_identity (C : Type*) [Field C] :
    let vp : Fin 2 → Polynomial C := ![Polynomial.X, Polynomial.X - 1]
    let v : Fin 2 → RatFunc C := ![RatFunc.X, RatFunc.X - 1]
    let c : RatFunc C := RatFunc.X / (RatFunc.X - 1)
    let ρA : Matrix (Fin 2) (Fin 2) (RatFunc C) :=
      Matrix.diagonal ![((counterexA C : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0), 1]
    IsPrimitiveGenerator ((RatFunc C) ∙ v) vp ∧
      (fun i ↦ shiftHom C (v i)) = c • (ρA *ᵥ v) ∧
      orderAt (0 : C) c = 1 ∧ orderAt (1 : C) c = -1 ∧
      (∀ s : C, s ≠ 0 → s ≠ 1 → orderAt s c = 0) ∧
      (1 : C) + ((1 : ℤ) * (0 : C) + (-1 : ℤ) * (1 : C)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩
  · rw [isPrimitiveGenerator_iff]
    refine ⟨?_, ![1, -1], ?_⟩
    · congr 1
      refine Set.singleton_eq_singleton_iff.mpr ?_
      ext i; fin_cases i <;> simp [RatFunc.algebraMap_X]
    · simp [Fin.sum_univ_two]
  · ext i
    fin_cases i <;> dsimp
    · rw [shiftHom_X, Matrix.mulVec_diagonal]
      simp only [counterexA, Matrix.of_apply, Matrix.cons_val_zero]
      have hx0 : (RatFunc.X : RatFunc C) ≠ 0 := ratFunc_X_ne_zero C
      have hx1 : (RatFunc.X : RatFunc C) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero C
      field_simp
      ring
    · rw [map_sub, map_one, shiftHom_X, Matrix.mulVec_diagonal]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
      rw [div_mul_cancel₀ _ (ratFunc_X_sub_one_ne_zero C)]
      ring
  · rw [orderAt_div 0 _ _ (ratFunc_X_ne_zero C) (ratFunc_X_sub_one_ne_zero C),
      show (RatFunc.X : RatFunc C) - 1 = RatFunc.X - RatFunc.C 1 by simp, orderAt_X_sub,
      show (RatFunc.X : RatFunc C) = RatFunc.X - RatFunc.C 0 by simp, orderAt_X_sub]
    simp [zero_ne_one]
  · rw [orderAt_div 1 _ _ (ratFunc_X_ne_zero C) (ratFunc_X_sub_one_ne_zero C),
      show (RatFunc.X : RatFunc C) - 1 = RatFunc.X - RatFunc.C 1 by simp, orderAt_X_sub,
      show (RatFunc.X : RatFunc C) = RatFunc.X - RatFunc.C 0 by simp, orderAt_X_sub]
    simp [one_ne_zero]
  · intro s hs0 hs1
    rw [orderAt_div s _ _ (ratFunc_X_ne_zero C) (ratFunc_X_sub_one_ne_zero C),
      show (RatFunc.X : RatFunc C) - 1 = RatFunc.X - RatFunc.C 1 by simp, orderAt_X_sub,
      show (RatFunc.X : RatFunc C) = RatFunc.X - RatFunc.C 0 by simp, orderAt_X_sub]
    simp [hs0, hs1]

/-! ### §4.6: Omitting Semisimplicity (`\label{sub_original_9_2}`) -/

/-- The unipotent matrix $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(C(x))$
of §4.6. -/
noncomputable def nonSemisimpleA (C : Type*) [Field C] :
    Matrix.GeneralLinearGroup (Fin 2) (RatFunc C) :=
  uPlus (RatFunc C) 1

/-- The fundamental matrix $Z(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(C(x))$ of §4.6. -/
noncomputable def nonSemisimpleZ (C : Type*) [Field C] :
    Matrix.GeneralLinearGroup (Fin 2) (RatFunc C) :=
  uPlus (RatFunc C) RatFunc.X

theorem nonSemisimple_shift_eq (C : Type*) [Field C] :
    (nonSemisimpleZ C : Matrix (Fin 2) (Fin 2) (RatFunc C)).map (shiftHom C) =
      (nonSemisimpleA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) *
        (nonSemisimpleZ C : Matrix (Fin 2) (Fin 2) (RatFunc C)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonSemisimpleZ, nonSemisimpleA, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- **§4.6** (`\label{sub_original_9_2}`): $(K, \sigma, Z)$ is a difference Picard--Vessiot ring
for $\sigma(Y) = A Y$ with trivial difference Galois group. -/
theorem nonSemisimple_isPV_and_trivial_gal (C : Type*) [Field C] :
    (shiftHom C).IsDifferencePicardVessiotRingFor (shiftHom C)
        (nonSemisimpleA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) (nonSemisimpleZ C) ∧
      Subsingleton (RingHom.DifferenceGal (shiftHom C) (shiftHom C)) :=
  self_pv_and_trivial_gal (nonSemisimpleA C) (nonSemisimpleZ C) (nonSemisimple_shift_eq C)

/-- The defining Hopf ideal of the upper-triangular unipotent subgroup $\mathbb{G}_a \subseteq
\mathrm{GL}_2$ cut out by $X_{00} - 1 = 0$, $X_{10} = 0$, $X_{11} - 1 = 0$. -/
noncomputable def uPlusHopfIdeal (C : Type u) [Field C] :
    TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) :=
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C 2
  let g := TauCeti.GeneralLinear.genericMatrix C 2
  let S : Set H := {g 0 0 - 1, g 1 0, g 1 1 - 1}
  let I : Ideal H := Ideal.span S
  let L := Ideal.leftTensorIdeal (R := C) (B := H) I
  let R := Ideal.rightTensorIdeal (R := C) (A := H) I
  TauCeti.HopfIdeal.ofSpan S
    (fun x hx ↦ by
      have h00 : g 0 0 - 1 ∈ I := Ideal.subset_span (by simp [S])
      have h10 : g 1 0 ∈ I := Ideal.subset_span (by simp [S])
      have h11 : g 1 1 - 1 ∈ I := Ideal.subset_span (by simp [S])
      have hL : ∀ {u v : H}, u ∈ I → u ⊗ₜ[C] v ∈ L ⊔ R :=
        fun hu ↦ Ideal.mem_sup_left (Ideal.tmul_mem_leftTensorIdeal C _ hu _)
      have hR : ∀ {u v : H}, v ∈ I → u ⊗ₜ[C] v ∈ L ⊔ R :=
        fun hv ↦ Ideal.mem_sup_right (Ideal.tmul_mem_rightTensorIdeal C _ _ hv)
      have hXij : ∀ i j : Fin 2, Coalgebra.comul (R := C) (g i j) =
          ∑ k : Fin 2, g i k ⊗ₜ[C] g k j := fun i j ↦ by
        simp only [g, TauCeti.GeneralLinear.genericMatrix_apply]
        exact TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X C 2 i j
      rcases hx with rfl | rfl | rfl
      · change Bialgebra.comulAlgHom C H (g 0 0 - 1) ∈ L ⊔ R
        rw [map_sub, map_one]
        change Coalgebra.comul (R := C) (g 0 0) - 1 ∈ L ⊔ R
        rw [hXij 0 0, Fin.sum_univ_two]
        have hid : (g 0 0 ⊗ₜ[C] g 0 0 + g 0 1 ⊗ₜ[C] g 1 0) - 1 ⊗ₜ[C] 1 =
            (g 0 0 - 1) ⊗ₜ[C] g 0 0 + 1 ⊗ₜ[C] (g 0 0 - 1) + g 0 1 ⊗ₜ[C] g 1 0 := by
          simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        rw [show (1 : H ⊗[C] H) = 1 ⊗ₜ[C] 1 from rfl, hid]
        exact add_mem (add_mem (hL h00) (hR h00)) (hR h10)
      · rw [hXij 1 0, Fin.sum_univ_two]
        exact add_mem (hL h10) (hR h10)
      · change Bialgebra.comulAlgHom C H (g 1 1 - 1) ∈ L ⊔ R
        rw [map_sub, map_one]
        change Coalgebra.comul (R := C) (g 1 1) - 1 ∈ L ⊔ R
        rw [hXij 1 1, Fin.sum_univ_two]
        have hid : (g 1 0 ⊗ₜ[C] g 0 1 + g 1 1 ⊗ₜ[C] g 1 1) - 1 ⊗ₜ[C] 1 =
            g 1 0 ⊗ₜ[C] g 0 1 + (g 1 1 - 1) ⊗ₜ[C] g 1 1 + 1 ⊗ₜ[C] (g 1 1 - 1) := by
          simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        rw [show (1 : H ⊗[C] H) = 1 ⊗ₜ[C] 1 from rfl, hid]
        exact add_mem (add_mem (hL h10) (hL h11)) (hR h11))
    (fun x hx ↦ by
      have hε : ∀ i j : Fin 2, Coalgebra.counit (R := C) (g i j) = if i = j then 1 else 0 :=
        fun i j ↦ by
          simp only [g, TauCeti.GeneralLinear.genericMatrix_apply]
          exact TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X C 2 i j
      rcases hx with rfl | rfl | rfl
      · change Bialgebra.counitAlgHom C H (g 0 0 - 1) = 0
        rw [map_sub, map_one]; change Coalgebra.counit (R := C) (g 0 0) - 1 = 0; simp [hε]
      · simp [hε]
      · change Bialgebra.counitAlgHom C H (g 1 1 - 1) = 0
        rw [map_sub, map_one]; change Coalgebra.counit (R := C) (g 1 1) - 1 = 0; simp [hε])
    (fun x hx ↦ by
      let d : H := TauCeti.GeneralLinear.determinantGroupLike C 2
      have h00 : g 0 0 - 1 ∈ I := Ideal.subset_span (by simp [S])
      have h10 : g 1 0 ∈ I := Ideal.subset_span (by simp [S])
      have h11 : g 1 1 - 1 ∈ I := Ideal.subset_span (by simp [S])
      have hd_def : d = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
        simp [d, g, TauCeti.GeneralLinear.determinantGroupLike_val, Matrix.det_fin_two]
      have hd1 : d - 1 ∈ I := by
        have hid : d - 1 = (g 0 0 - 1) * g 1 1 + (g 1 1 - 1) - g 0 1 * g 1 0 := by
          rw [hd_def]; ring
        rw [hid]
        exact I.sub_mem (I.add_mem (I.mul_mem_right _ h00) h11) (I.mul_mem_left _ h10)
      have hmul_d : ∀ y : H, y * d ∈ I → y ∈ I := fun y hy ↦ by
        have hy' : y = y * d - y * (d - 1) := by ring
        rw [hy']
        exact I.sub_mem hy (I.mul_mem_left y hd1)
      have hd_mul : HopfAlgebra.antipode C d * d = 1 := by
        change (TauCeti.GeneralLinear.determinantGroupLike C 2)⁻¹.val *
          (TauCeti.GeneralLinear.determinantGroupLike C 2).val = 1
        rw [← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one]
      have hS00 : HopfAlgebra.antipode C (g 0 0) * d = g 1 1 := by
        have := TauCeti.GeneralLinear.antipode_genericMatrix C 2 0 0
        rw [this, mul_assoc, mul_comm (g.adjugate 0 0) d, ← mul_assoc, hd_mul, one_mul]
        simp [Matrix.adjugate_fin_two]
      have hS10 : HopfAlgebra.antipode C (g 1 0) * d = -g 1 0 := by
        have := TauCeti.GeneralLinear.antipode_genericMatrix C 2 1 0
        rw [this, mul_assoc, mul_comm (g.adjugate 1 0) d, ← mul_assoc, hd_mul, one_mul]
        simp [Matrix.adjugate_fin_two]
      have hS11 : HopfAlgebra.antipode C (g 1 1) * d = g 0 0 := by
        have := TauCeti.GeneralLinear.antipode_genericMatrix C 2 1 1
        rw [this, mul_assoc, mul_comm (g.adjugate 1 1) d, ← mul_assoc, hd_mul, one_mul]
        simp [Matrix.adjugate_fin_two]
      rcases hx with rfl | rfl | rfl
      · apply hmul_d
        change (HopfAlgebra.antipodeAlgHom C H (g 0 0 - 1)) * d ∈ I
        rw [map_sub, map_one, sub_mul, one_mul]
        change HopfAlgebra.antipode C (g 0 0) * d - d ∈ I
        rw [hS00]
        have hid : g 1 1 - d = (g 1 1 - 1) - (d - 1) := by ring
        rw [hid]
        exact I.sub_mem h11 hd1
      · apply hmul_d
        rw [hS10]
        exact I.neg_mem h10
      · apply hmul_d
        change (HopfAlgebra.antipodeAlgHom C H (g 1 1 - 1)) * d ∈ I
        rw [map_sub, map_one, sub_mul, one_mul]
        change HopfAlgebra.antipode C (g 1 1) * d - d ∈ I
        rw [hS11]
        have hid : g 0 0 - d = (g 0 0 - 1) - (d - 1) := by ring
        rw [hid]
        exact I.sub_mem h00 hd1)

/-- **§4.6** (`\label{sub_original_9_2}`): For `nonSemisimpleA`, the singularity set is empty,
the limit at infinity is `nonSemisimpleA` itself (not semisimple), $T_A = \mathbb{G}_a$
(`uPlusHopfIdeal C`), and `v = ![x, 1]` satisfies $\sigma(v) = A v$ without any constant
generator. -/
theorem nonSemisimpleA_coeffGroup_and_counterexample {C : Type u} [Field C] [CharZero C] :
    coeffGroupHopfIdeal (nonSemisimpleA C) = uPlusHopfIdeal C ∧
      poleSet (nonSemisimpleA C) = ∅ ∧
      HasZeroFirstJetAtInfty (nonSemisimpleA C : Matrix (Fin 2) (Fin 2) (RatFunc C))
        (uPlus C 1 : Matrix (Fin 2) (Fin 2) C) ∧
      ¬ Module.End.IsSemisimple (Matrix.toLin' (uPlus C 1 : Matrix (Fin 2) (Fin 2) C)) ∧
      ((fun i ↦ shiftHom C ((![RatFunc.X, (1 : RatFunc C)] : Fin 2 → RatFunc C) i)) =
        (nonSemisimpleA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) *ᵥ
          ![RatFunc.X, (1 : RatFunc C)]) ∧
      ¬ ∃ (f : RatFunc C) (w : Fin 2 → C), f ≠ 0 ∧ w ≠ 0 ∧
        (![RatFunc.X, (1 : RatFunc C)] : Fin 2 → RatFunc C) = f • (RatFunc.C ∘ w) := by
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C 2
  have hex := example_glTwo_nonconstant_line (C := C)
  dsimp only at hex
  obtain ⟨_, hpole, hjet, _, hnotconst⟩ := hex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨P, m, hx_eq⟩ := coordinateHopfAlgebra_exists_num_pow_det 2 x
      let Q : Polynomial C := MvPolynomial.aeval
        (fun ij : Fin 2 × Fin 2 ↦
          if ij = (0, 1) then Polynomial.X else if ij = (1, 0) then 0 else 1) P
      have hQ_eval : ∀ s : C,
          MvPolynomial.eval
            (fun ij : Fin 2 × Fin 2 ↦ (uPlus C s : Matrix (Fin 2) (Fin 2) C) ij.1 ij.2) P =
            Q.eval s := fun s ↦ by
        dsimp [Q]
        clear hx_eq
        let g_eval : Fin 2 × Fin 2 → Polynomial C := fun ij ↦
          if ij = (0, 1) then Polynomial.X else if ij = (1, 0) then 0 else 1
        have hrec : ∀ p : MvPolynomial (Fin 2 × Fin 2) C,
            MvPolynomial.eval
              (fun ij : Fin 2 × Fin 2 ↦ (uPlus C s : Matrix (Fin 2) (Fin 2) C) ij.1 ij.2) p =
              (MvPolynomial.aeval g_eval p).eval s := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq =>
            rw [MvPolynomial.eval_add, map_add, Polynomial.eval_add]
            exact congrArg₂ (· + ·) hp hq
          | mul_X p ij hp =>
            rcases ij with ⟨i, j⟩
            rw [map_mul (MvPolynomial.aeval g_eval), Polynomial.eval_mul, ← hp]
            fin_cases i <;> fin_cases j <;> simp [g_eval, uPlus_coe]
        exact hrec P
      have hAs : ∀ i j : Fin 2,
          HasNoPoleAt (0 : C) (((nonSemisimpleA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) i j)) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [nonSemisimpleA, uPlus_coe, Matrix.of_apply]
        · exact hasNoPoleAt_one 0
        · exact hasNoPoleAt_one 0
        · exact hasNoPoleAt_zero 0
        · exact hasNoPoleAt_one 0
      have hAinvs : ∀ i j : Fin 2,
          HasNoPoleAt (0 : C)
            ((↑(nonSemisimpleA C)⁻¹ : Matrix (Fin 2) (Fin 2) (RatFunc C)) i j) := by
        intro i j
        have hinv :
            (↑(nonSemisimpleA C)⁻¹ : Matrix (Fin 2) (Fin 2) (RatFunc C)) = !![1, -1; 0, 1] := by
          have : uPlus (RatFunc C) (-1) = (nonSemisimpleA C)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [show nonSemisimpleA C = uPlus (RatFunc C) 1 from rfl, uPlus_mul, neg_add_cancel]
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [← this, uPlus_coe]
        rw [congrFun (congrFun hinv i) j]
        fin_cases i <;> fin_cases j
        · exact hasNoPoleAt_one 0
        · exact hasNoPoleAt_neg (hasNoPoleAt_one 0)
        · exact hasNoPoleAt_zero 0
        · exact hasNoPoleAt_one 0
      have hpt0 := eval_at_localRing_eq_zero_of_mem_coeffGroup (nonSemisimpleA C) 0 hAs hAinvs
      have hu1_mem : (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (uPlus C 1) ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup H
            (coeffGroupHopfIdeal (nonSemisimpleA C)) (CommAlgCat.of C C) := by
        convert hpt0 using 2
        ext i j
        rw [Matrix.GeneralLinearGroup.map_apply]
        fin_cases i <;> fin_cases j <;> simp [nonSemisimpleA]
      have hQ_inf : ∀ k : ℕ, Q.IsRoot (k : C) := fun k ↦ by
        rw [Polynomial.IsRoot.def, ← hQ_eval (k : C)]
        have hk_mem : (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (uPlus C (k : C)) ∈
            TauCeti.CommHopfAlgCat.quotientPointsSubgroup H
              (coeffGroupHopfIdeal (nonSemisimpleA C)) (CommAlgCat.of C C) := by
          have hkpow :
              ((TauCeti.GeneralLinear.pointsMulEquiv (R := C) (A := CommAlgCat.of C C) 2).symm
                (uPlus C 1)) ^ k =
              (TauCeti.GeneralLinear.pointsMulEquiv (R := C) (A := CommAlgCat.of C C) 2).symm
                (uPlus C (k : C)) := by
            rw [← map_pow, uPlus_pow, mul_one]
          rw [← hkpow]
          exact Subgroup.pow_mem _ hu1_mem k
        rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hk_mem
        exact (eval_coordinateHopfAlgebra_eq_zero_iff 2 x P m hx_eq (uPlus C (k : C))).mp
          (hk_mem x hx)
      have hinj : Function.Injective (fun k : ℕ ↦ (k : C)) := Nat.cast_injective
      have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
        ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hQ_inf k))
      let g := TauCeti.GeneralLinear.genericMatrix C 2
      let q_hom : MvPolynomial (Fin 2 × Fin 2) C →ₐ[C] H :=
        AlgHom.comp (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C 2).toAlgHom
          (TauCeti.GeneralLinear.coordinateRingMap C 2)
      have hsub_mem : ∀ p : MvPolynomial (Fin 2 × Fin 2) C,
          q_hom p - q_hom (Polynomial.aeval (R := C) (MvPolynomial.X (0, 1))
            (MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 ↦
              (if ij = (0, 1) then Polynomial.X else if ij = (1, 0) then 0 else 1 :
                Polynomial C)) p)) ∈
            (uPlusHopfIdeal C).toIdeal := by
        intro p
        have hu_span : (uPlusHopfIdeal C).toIdeal =
            Ideal.span {g 0 0 - 1, g 1 0, g 1 1 - 1} := by
          rw [uPlusHopfIdeal, TauCeti.HopfIdeal.ofSpan_toIdeal]
        have h00 : q_hom (MvPolynomial.X (0, 0)) - 1 ∈ (uPlusHopfIdeal C).toIdeal := by
          rw [hu_span]
          have : g 0 0 - 1 ∈ Ideal.span {g 0 0 - 1, g 1 0, g 1 1 - 1} :=
            Ideal.subset_span (by simp)
          simpa [q_hom, g] using this
        have h10 : q_hom (MvPolynomial.X (1, 0)) ∈ (uPlusHopfIdeal C).toIdeal := by
          rw [hu_span]
          have : g 1 0 ∈ Ideal.span {g 0 0 - 1, g 1 0, g 1 1 - 1} :=
            Ideal.subset_span (by simp)
          simpa [q_hom, g] using this
        have h11 : q_hom (MvPolynomial.X (1, 1)) - 1 ∈ (uPlusHopfIdeal C).toIdeal := by
          rw [hu_span]
          have : g 1 1 - 1 ∈ Ideal.span {g 0 0 - 1, g 1 0, g 1 1 - 1} :=
            Ideal.subset_span (by simp)
          simpa [q_hom, g] using this
        let φ : MvPolynomial (Fin 2 × Fin 2) C →+* H ⧸ (uPlusHopfIdeal C).toIdeal :=
          (Ideal.Quotient.mk (uPlusHopfIdeal C).toIdeal).comp q_hom.toRingHom
        rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, sub_eq_zero]
        change φ p = φ _
        induction p using MvPolynomial.induction_on with
        | C a => simp [φ]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a ij ha =>
          rcases ij with ⟨i, j⟩
          rw [map_mul, map_mul, map_mul, map_mul, ha]
          congr 1
          fin_cases i <;> fin_cases j <;> dsimp
          · rw [MvPolynomial.aeval_X]
            dsimp
            rw [map_one, map_one, ← sub_eq_zero]
            change Ideal.Quotient.mk (uPlusHopfIdeal C).toIdeal
              (q_hom (MvPolynomial.X (0, 0)) - 1) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr h00
          · simp
          · rw [MvPolynomial.aeval_X]
            dsimp
            rw [map_zero, map_zero]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr h10
          · rw [MvPolynomial.aeval_X]
            dsimp
            rw [map_one, map_one, ← sub_eq_zero]
            change Ideal.Quotient.mk (uPlusHopfIdeal C).toIdeal
              (q_hom (MvPolynomial.X (1, 1)) - 1) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr h11
      have hx_d : x * (TauCeti.GeneralLinear.determinantGroupLike C 2 : H) ^ m ∈
          (uPlusHopfIdeal C).toIdeal := by
        rw [hx_eq]
        have hspec := hsub_mem P
        change q_hom P - q_hom (Polynomial.aeval (R := C) (MvPolynomial.X (0, 1)) Q) ∈
          (uPlusHopfIdeal C).toIdeal at hspec
        rw [hQ0, map_zero, map_zero, sub_zero] at hspec
        exact hspec
      have hdet : (TauCeti.GeneralLinear.determinantGroupLike C 2 : H) - 1 ∈
          (uPlusHopfIdeal C).toIdeal := by
        have hu_span : (uPlusHopfIdeal C).toIdeal =
            Ideal.span {g 0 0 - 1, g 1 0, g 1 1 - 1} := by
          rw [uPlusHopfIdeal, TauCeti.HopfIdeal.ofSpan_toIdeal]
        have h00 : g 0 0 - 1 ∈ (uPlusHopfIdeal C).toIdeal := by
          rw [hu_span]; exact Ideal.subset_span (by simp)
        have h10 : g 1 0 ∈ (uPlusHopfIdeal C).toIdeal := by
          rw [hu_span]; exact Ideal.subset_span (by simp)
        have h11 : g 1 1 - 1 ∈ (uPlusHopfIdeal C).toIdeal := by
          rw [hu_span]; exact Ideal.subset_span (by simp)
        have hd_def : (TauCeti.GeneralLinear.determinantGroupLike C 2 : H) - 1 =
            (g 0 0 - 1) * g 1 1 + (g 1 1 - 1) - g 0 1 * g 1 0 := by
          simp [g, TauCeti.GeneralLinear.determinantGroupLike_val, Matrix.det_fin_two]; ring
        rw [hd_def]
        exact (uPlusHopfIdeal C).toIdeal.sub_mem
          ((uPlusHopfIdeal C).toIdeal.add_mem ((uPlusHopfIdeal C).toIdeal.mul_mem_right _ h00) h11)
          ((uPlusHopfIdeal C).toIdeal.mul_mem_left _ h10)
      exact ideal_mem_of_det_pow_mul 2 (uPlusHopfIdeal C) x m hdet hx_d
    · refine le_coeffGroupHopfIdeal_of_mem ?_
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      change x ∈ (uPlusHopfIdeal C).toIdeal at hx
      change ((TauCeti.GeneralLinear.pointsMulEquiv 2).symm (nonSemisimpleA C)).ofConv x ∈
        (⊥ : Ideal (RatFunc C))
      rw [← Ideal.mem_comap]
      have hspan : (uPlusHopfIdeal C).toIdeal ≤
          Ideal.comap
            ((TauCeti.GeneralLinear.pointsMulEquiv 2).symm (nonSemisimpleA C)).ofConv.toRingHom
            ⊥ := by
        rw [uPlusHopfIdeal, TauCeti.HopfIdeal.ofSpan_toIdeal, Ideal.span_le]
        have hgen : ∀ i j : Fin 2,
            ((TauCeti.GeneralLinear.pointsMulEquiv 2).symm (nonSemisimpleA C)).ofConv
              (TauCeti.GeneralLinear.genericMatrix C 2 i j) =
            (nonSemisimpleA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) i j := fun i j ↦ by
          rw [TauCeti.GeneralLinear.genericMatrix_apply,
            ← TauCeti.GeneralLinear.pointToGeneralLinear_apply,
            ← TauCeti.GeneralLinear.pointsMulEquiv_apply,
            (TauCeti.GeneralLinear.pointsMulEquiv 2).apply_symm_apply]
        rintro y (rfl | rfl | rfl)
        · change ((TauCeti.GeneralLinear.pointsMulEquiv 2).symm (nonSemisimpleA C)).ofConv
              (TauCeti.GeneralLinear.genericMatrix C 2 0 0 - 1) = 0
          rw [map_sub, map_one, hgen 0 0]
          simp [nonSemisimpleA]
        · change ((TauCeti.GeneralLinear.pointsMulEquiv 2).symm (nonSemisimpleA C)).ofConv
              (TauCeti.GeneralLinear.genericMatrix C 2 1 0) = 0
          rw [hgen 1 0]
          simp [nonSemisimpleA]
        · change ((TauCeti.GeneralLinear.pointsMulEquiv 2).symm (nonSemisimpleA C)).ofConv
              (TauCeti.GeneralLinear.genericMatrix C 2 1 1 - 1) = 0
          rw [map_sub, map_one, hgen 1 1]
          simp [nonSemisimpleA]
      exact hspan hx
  · rw [(TauCeti.GeneralLinear.pointsMulEquiv 2).apply_symm_apply] at hpole
    convert hpole using 2
    exact Units.ext rfl
  · rw [(TauCeti.GeneralLinear.pointsMulEquiv 2).apply_symm_apply] at hjet
    rw [hasZeroFirstJetAtInfty_iff] at hjet ⊢
    intro i j
    simpa [nonSemisimpleA, uPlus_coe] using hjet i j
  · intro hend
    set T : Module.End C (Fin 2 → C) :=
      Matrix.toLin' (uPlus C 1 : Matrix (Fin 2) (Fin 2) C) -
        algebraMap C (Module.End C (Fin 2 → C)) 1
    have hT_ss : T.IsSemisimple :=
      (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : C))).mpr hend
    have hT_nil : IsNilpotent T := ⟨2, by
      apply LinearMap.ext
      intro w
      have hx : ∀ y : Fin 2 → C, T y = ![y 1, 0] := fun y ↦ by
        ext j
        fin_cases j <;> simp [T, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      simp only [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hx (T w), hx w]
      ext j
      fin_cases j <;> simp⟩
    have hT0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hT_nil hT_ss
    have h10 := congrFun (LinearMap.congr_fun hT0 (Pi.single 1 1)) 0
    simp [T, Matrix.toLin'_apply] at h10
  · ext i
    fin_cases i <;> simp [nonSemisimpleA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨f, w, _, _, hvw⟩
    apply hnotconst
    have hv0 := congrFun hvw 0
    have hv1 := congrFun hvw 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at hv0 hv1
    have hw1_ne : w 1 ≠ 0 := fun hw1 ↦ by
      rw [hw1, map_zero, mul_zero] at hv1
      exact one_ne_zero hv1
    have hX : RatFunc.C (w 1) * RatFunc.X = RatFunc.C (w 0) := by
      calc RatFunc.C (w 1) * RatFunc.X
          = RatFunc.C (w 1) * (f * RatFunc.C (w 0)) := by rw [hv0]
        _ = (f * RatFunc.C (w 1)) * RatFunc.C (w 0) := by ring
        _ = RatFunc.C (w 0) := by rw [← hv1, one_mul]
    let _ : DecidableEq (RatFunc C) := Classical.decEq _
    have hval := congrArg (RatFunc.inftyValuation C) hX
    rw [map_mul, RatFunc.inftyValuation.C _ hw1_ne, RatFunc.inftyValuation.X, one_mul] at hval
    have hc_le : RatFunc.inftyValuation C (RatFunc.C (w 0)) ≤ 1 := by
      by_cases hw00 : w 0 = 0
      · simp [hw00]
      · rw [RatFunc.inftyValuation.C _ hw00]
    rw [← hval] at hc_le
    exact absurd hc_le (not_le_of_gt (by decide))

/-! ### §4.7: Allowing a First-Order Term at Infinity (`\label{sub_original_9_3}`) -/

/-- The matrix $A(x) = \begin{pmatrix} 1 + x^{-1} + x^{-2} & -x^{-1} \\ x^{-2} & 1 - x^{-1}
\end{pmatrix} \in \mathrm{GL}_2(C(x))$ of §4.7. -/
noncomputable def firstOrderA (C : Type*) [Field C] :
    Matrix.GeneralLinearGroup (Fin 2) (RatFunc C) :=
  ⟨!![1 + RatFunc.X⁻¹ + (RatFunc.X ^ 2)⁻¹, -RatFunc.X⁻¹;
      (RatFunc.X ^ 2)⁻¹, 1 - RatFunc.X⁻¹],
   !![1 - RatFunc.X⁻¹, RatFunc.X⁻¹;
      -(RatFunc.X ^ 2)⁻¹, 1 + RatFunc.X⁻¹ + (RatFunc.X ^ 2)⁻¹],
    by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring,
    by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩

/-- **§4.7** (`\label{sub_original_9_3}`): `firstOrderA` has determinant $1$, finite poles only at
$0$, limit $I$ at $\infty$ (which is semisimple), fails the zero-first-jet condition at $\infty$,
satisfies $\sigma(v) = A v$ for $v = (x, 1)^{\mathsf{T}}$, and $K v$ has no nonzero constant
generator. -/
theorem firstOrder_counterexample (C : Type*) [Field C] :
    (firstOrderA C : Matrix (Fin 2) (Fin 2) (RatFunc C)).det = 1 ∧
      poleSet (firstOrderA C) ⊆ {0} ∧
      ¬ HasZeroFirstJetAtInfty (firstOrderA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 ∧
      ((fun i ↦ shiftHom C ((![RatFunc.X, (1 : RatFunc C)] : Fin 2 → RatFunc C) i)) =
        (firstOrderA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) *ᵥ
          ![RatFunc.X, (1 : RatFunc C)]) ∧
      ¬ ∃ (f : RatFunc C) (w : Fin 2 → C), f ≠ 0 ∧ w ≠ 0 ∧
        (![RatFunc.X, (1 : RatFunc C)] : Fin 2 → RatFunc C) = f • (RatFunc.C ∘ w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [firstOrderA, Matrix.det_fin_two]; ring
  · intro s hs
    rw [Finset.mem_singleton]
    by_contra hs0
    rw [mem_poleSet_iff] at hs
    rcases hs with ⟨i, j, hi⟩
    have hx : HasNoPoleAt s ((RatFunc.X : RatFunc C)⁻¹) := by
      rw [inv_eq_one_div, ← map_one (algebraMap (Polynomial C) (RatFunc C)),
        ← RatFunc.algebraMap_X]
      exact hasNoPoleAt_div 1 Polynomial.X (by simpa using hs0)
    have hx2 : HasNoPoleAt s (((RatFunc.X : RatFunc C) ^ 2)⁻¹) := by
      rw [inv_eq_one_div, ← map_one (algebraMap (Polynomial C) (RatFunc C)),
        ← RatFunc.algebraMap_X, ← map_pow]
      exact hasNoPoleAt_div 1 (Polynomial.X ^ 2) (by simpa using pow_ne_zero 2 hs0)
    have hpos :
        ∀ a b, HasNoPoleAt s ((firstOrderA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) a b) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp only [firstOrderA, Matrix.of_apply]
      · exact hasNoPoleAt_add (hasNoPoleAt_add (hasNoPoleAt_one s) hx) hx2
      · exact hasNoPoleAt_neg hx
      · exact hx2
      · exact hasNoPoleAt_sub (hasNoPoleAt_one s) hx
    have hneg : ∀ a b,
        HasNoPoleAt s
          ((↑(firstOrderA C)⁻¹ : Matrix (Fin 2) (Fin 2) (RatFunc C)) a b) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp only [firstOrderA, Matrix.of_apply, Inv.inv]
      · exact hasNoPoleAt_sub (hasNoPoleAt_one s) hx
      · exact hx
      · exact hasNoPoleAt_neg hx2
      · exact hasNoPoleAt_add (hasNoPoleAt_add (hasNoPoleAt_one s) hx) hx2
    rcases hi with h1 | h2
    · exact h1 (hpos i j)
    · exact h2 (hneg i j)
  · intro hjet
    rw [hasZeroFirstJetAtInfty_iff] at hjet
    have h01 := hjet 0 1
    simp only [firstOrderA, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), map_zero,
      sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    rw [isOrderMinusTwo_iff] at h01
    let _ : DecidableEq (RatFunc C) := Classical.decEq _
    have hval : RatFunc.inftyValuation C (-((RatFunc.X : RatFunc C)⁻¹)) =
        WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
      rw [Valuation.map_neg, map_inv₀, RatFunc.inftyValuation.X]
      rfl
    rw [hval] at h01
    exact absurd (WithZero.coe_le_coe.mp h01) (by decide)
  · ext i
    fin_cases i <;> dsimp
    · simp only [firstOrderA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, shiftHom_X]
      have hxx : (RatFunc.X : RatFunc C)⁻¹ * RatFunc.X = 1 :=
        inv_mul_cancel₀ (ratFunc_X_ne_zero C)
      have hx2x : ((RatFunc.X : RatFunc C) ^ 2)⁻¹ * RatFunc.X = (RatFunc.X : RatFunc C)⁻¹ := by
        rw [pow_two, mul_inv, mul_assoc, hxx, mul_one]
      rw [add_mul, add_mul, one_mul, hxx, hx2x]; ring
    · simp only [firstOrderA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, map_one]
      have hxx : (RatFunc.X : RatFunc C)⁻¹ * RatFunc.X = 1 :=
        inv_mul_cancel₀ (ratFunc_X_ne_zero C)
      have hx2x : ((RatFunc.X : RatFunc C) ^ 2)⁻¹ * RatFunc.X = (RatFunc.X : RatFunc C)⁻¹ := by
        rw [pow_two, mul_inv, mul_assoc, hxx, mul_one]
      rw [hx2x]; ring
  · rintro ⟨f, w, _, _, hvw⟩
    have hv0 := congrFun hvw 0
    have hv1 := congrFun hvw 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at hv0 hv1
    have hw1_ne : w 1 ≠ 0 := fun hw1 ↦ by
      rw [hw1, map_zero, mul_zero] at hv1
      exact one_ne_zero hv1
    have hX : RatFunc.C (w 1) * RatFunc.X = RatFunc.C (w 0) := by
      calc RatFunc.C (w 1) * RatFunc.X
          = RatFunc.C (w 1) * (f * RatFunc.C (w 0)) := by rw [hv0]
        _ = (f * RatFunc.C (w 1)) * RatFunc.C (w 0) := by ring
        _ = RatFunc.C (w 0) := by rw [← hv1, one_mul]
    let _ : DecidableEq (RatFunc C) := Classical.decEq _
    have hval := congrArg (RatFunc.inftyValuation C) hX
    rw [map_mul, RatFunc.inftyValuation.C _ hw1_ne, RatFunc.inftyValuation.X, one_mul] at hval
    have hc_le : RatFunc.inftyValuation C (RatFunc.C (w 0)) ≤ 1 := by
      by_cases hw00 : w 0 = 0
      · simp [hw00]
      · rw [RatFunc.inftyValuation.C _ hw00]
    rw [← hval] at hc_le
    exact absurd hc_le (not_le_of_gt (WithZero.coe_lt_coe.mpr (by decide)))

private lemma ce_isOrderMinusTwo_add {C : Type*} [Field C] {a b : RatFunc C}
    (ha : IsOrderMinusTwo a) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a + b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [isOrderMinusTwo_iff] at ha hb ⊢
  exact ((RatFunc.inftyValuation C).map_add a b).trans (max_le ha hb)

private lemma ce_isOrderMinusTwo_sub {C : Type*} [Field C] {a b : RatFunc C}
    (ha : IsOrderMinusTwo a) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a - b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [sub_eq_add_neg]
  rw [isOrderMinusTwo_iff] at ha hb ⊢
  exact ((RatFunc.inftyValuation C).map_add a (-b)).trans
    (max_le ha (by simpa [Valuation.map_neg] using hb))

private lemma ce_isOrderMinusTwo_mul {C : Type*} [Field C] {a b : RatFunc C}
    (ha : a ∈ inftySubring C) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a * b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [mem_inftySubring] at ha
  rw [isOrderMinusTwo_iff] at hb ⊢
  rw [map_mul]
  simpa only [one_mul] using mul_le_mul' ha hb

private lemma ce_isOrderMinusTwo_C_sq {C : Type*} [Field C] (c : C) :
    IsOrderMinusTwo (RatFunc.C c * (RatFunc.X : RatFunc C)⁻¹ ^ 2) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  by_cases hc : c = 0
  · simp [hc]
  rw [isOrderMinusTwo_iff, map_mul, map_pow, RatFunc.inftyValuation.C _ hc,
    inftyValuation_X_inv, one_mul, ← WithZero.coe_pow]
  exact WithZero.coe_le_coe.mpr (by decide)

private lemma ce_isOrderMinusTwo_sum {ι C : Type*} [Field C] (s : Finset ι) (f : ι → RatFunc C)
    (hf : ∀ i ∈ s, IsOrderMinusTwo (f i)) : IsOrderMinusTwo (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ce_isOrderMinusTwo_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ce_mem_inftySubring_of_ord2 {C : Type*} [Field C] {a : RatFunc C}
    (ha : IsOrderMinusTwo a) : a ∈ inftySubring C := by
  rw [mem_inftySubring]
  rw [isOrderMinusTwo_iff] at ha
  exact ha.trans (WithZero.coe_le_coe.mpr (by decide))

private lemma ce_eq_zero_of_ord2 {C : Type*} [Field C] {a b : C}
    (h : IsOrderMinusTwo (RatFunc.C a + RatFunc.C b * (RatFunc.X : RatFunc C)⁻¹)) :
    a = 0 ∧ b = 0 := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hb_lt : RatFunc.inftyValuation C (RatFunc.C b * (RatFunc.X : RatFunc C)⁻¹) < 1 := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · rw [map_mul, RatFunc.inftyValuation.C _ hb0, inftyValuation_X_inv, one_mul]
      exact WithZero.coe_lt_coe.mpr (by decide)
  have ha : a = 0 := by
    by_contra ha0
    have hval := inftyValuation_add_eq_of_lt (RatFunc.inftyValuation.C _ ha0) hb_lt
    rw [isOrderMinusTwo_iff, hval] at h
    exact absurd h (not_le_of_gt (WithZero.coe_lt_coe.mpr (by decide)))
  refine ⟨ha, ?_⟩
  by_contra hb0
  rw [ha, map_zero, zero_add, isOrderMinusTwo_iff, map_mul,
    RatFunc.inftyValuation.C _ hb0, inftyValuation_X_inv, one_mul] at h
  exact absurd h (not_le_of_gt (WithZero.coe_lt_coe.mpr (by decide)))

private lemma ce_poly_mul_ord2 {C : Type*} [Field C] (p : Polynomial C)
    (d : ℕ) (hd : p.natDegree ≤ d) :
    IsOrderMinusTwo (algebraMap (Polynomial C) (RatFunc C) p * (RatFunc.X : RatFunc C)⁻¹ ^ d -
      (RatFunc.C (p.coeff d) +
        RatFunc.C (if d = 0 then 0 else p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹)) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hp := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd0' : d = 0 := by omega
    subst hd0'; rw [hp]; simp [RatFunc.algebraMap_C]
  · have h1 : algebraMap (Polynomial C) (RatFunc C) p =
        RatFunc.C (p.coeff 0) + RatFunc.C (p.coeff 1) * RatFunc.X := by
      conv_lhs => rw [hp, Finset.sum_range_succ, Finset.sum_range_one]
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [h1]
    simp only [pow_one, one_ne_zero, ↓reduceIte, Nat.sub_self]
    have hX_inv : (RatFunc.X : RatFunc C) * (RatFunc.X : RatFunc C)⁻¹ = 1 :=
      mul_inv_cancel₀ (ratFunc_X_ne_zero C)
    rw [add_mul, mul_assoc, hX_inv, mul_one,
      show RatFunc.C (p.coeff 0) * (RatFunc.X : RatFunc C)⁻¹ + RatFunc.C (p.coeff 1) -
        (RatFunc.C (p.coeff 1) + RatFunc.C (p.coeff 0) * (RatFunc.X : RatFunc C)⁻¹) = 0 by ring]
    exact isOrderMinusTwo_zero
  · have hd_split : d + 1 = (d - 1) + 1 + 1 := by omega
    let r : Polynomial C := ∑ k ∈ Finset.range (d - 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
    have hp_split : p = r + Polynomial.C (p.coeff (d - 1)) * Polynomial.X ^ (d - 1) +
        Polynomial.C (p.coeff d) * Polynomial.X ^ d := by
      conv_lhs =>
        rw [hp, Nat.succ_eq_add_one, hd_split, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hdiff : algebraMap (Polynomial C) (RatFunc C) p * (RatFunc.X : RatFunc C)⁻¹ ^ d -
        (RatFunc.C (p.coeff d) +
          RatFunc.C (if d = 0 then 0 else p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹) =
        algebraMap (Polynomial C) (RatFunc C) r * (RatFunc.X : RatFunc C)⁻¹ ^ d := by
      have hd0 : d ≠ 0 := by omega
      have hX_inv : (RatFunc.X : RatFunc C) * (RatFunc.X : RatFunc C)⁻¹ = 1 :=
        mul_inv_cancel₀ (ratFunc_X_ne_zero C)
      have hXd : (RatFunc.X : RatFunc C) ^ d * (RatFunc.X : RatFunc C)⁻¹ ^ d = 1 := by
        rw [← mul_pow, hX_inv, one_pow]
      have hXd1 : (RatFunc.X : RatFunc C) ^ (d - 1) * (RatFunc.X : RatFunc C)⁻¹ ^ d =
          (RatFunc.X : RatFunc C)⁻¹ := by
        have hpow : (d - 1) + 1 = d := Nat.sub_add_cancel (by omega)
        conv_lhs => enter [2]; rw [← hpow, pow_succ (RatFunc.X : RatFunc C)⁻¹]
        rw [← mul_assoc, ← mul_pow, hX_inv, one_pow, one_mul]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
      conv_lhs => enter [1, 1]; rw [hp_split]
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      calc (algebraMap (Polynomial C) (RatFunc C) r +
              RatFunc.C (p.coeff (d - 1)) * RatFunc.X ^ (d - 1) +
              RatFunc.C (p.coeff d) * RatFunc.X ^ d) * (RatFunc.X : RatFunc C)⁻¹ ^ d -
            (RatFunc.C (p.coeff d) + RatFunc.C (p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹)
          = algebraMap (Polynomial C) (RatFunc C) r * (RatFunc.X : RatFunc C)⁻¹ ^ d +
              RatFunc.C (p.coeff (d - 1)) *
                (RatFunc.X ^ (d - 1) * (RatFunc.X : RatFunc C)⁻¹ ^ d) +
              RatFunc.C (p.coeff d) * (RatFunc.X ^ d * (RatFunc.X : RatFunc C)⁻¹ ^ d) -
            (RatFunc.C (p.coeff d) + RatFunc.C (p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹) := by
              ring
        _ = algebraMap (Polynomial C) (RatFunc C) r * (RatFunc.X : RatFunc C)⁻¹ ^ d := by
              rw [hXd1, hXd, mul_one]; ring
    rw [hdiff]
    by_cases hr0 : r = 0
    · simp [hr0]
    have hr_deg : r.natDegree + 2 ≤ d := by
      have hlt : r.natDegree < d - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun k hk ↦ ?_⟩
        rw [Finset.mem_range] at hk
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt hk
      omega
    rw [isOrderMinusTwo_iff, map_mul, map_pow, RatFunc.inftyValuation_apply,
      @RatFunc.inftyValuation.polynomial C _ (Classical.decEq _) r hr0, inftyValuation_X_inv,
      ← WithZero.coe_pow]
    change WithZero.coe (Multiplicative.ofAdd (r.natDegree : ℤ)) *
        WithZero.coe ((Multiplicative.ofAdd (-1 : ℤ)) ^ d) ≤
      WithZero.coe (Multiplicative.ofAdd (-2 : ℤ))
    rw [← WithZero.coe_mul, ← ofAdd_nsmul, ← ofAdd_add, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le, nsmul_eq_mul]
    omega

private lemma ce_shiftEquiv_deg {C : Type*} [Field C] (p : Polynomial C)
    (d : ℕ) (hd : p.natDegree ≤ d) : (Polynomial.shiftEquiv C p).natDegree ≤ d := by
  have hp := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  have hsh : Polynomial.shiftEquiv C p =
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k := by
    conv_lhs => rw [hp]; simp [map_sum, map_mul, map_pow]
  rw [hsh]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k hk ↦ ?_⟩
  rw [Finset.mem_range] at hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hdeg : ((Polynomial.X + 1 : Polynomial C) ^ k).natDegree = k := by
    rw [← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : C)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  rw [hdeg]; omega

private lemma ce_shiftEquiv_coeffs {C : Type*} [Field C] (p : Polynomial C)
    (d : ℕ) (hd : p.natDegree ≤ d) :
    (Polynomial.shiftEquiv C p).coeff d = p.coeff d ∧
      (1 ≤ d → (Polynomial.shiftEquiv C p).coeff (d - 1) =
        (d : C) * p.coeff d + p.coeff (d - 1)) := by
  have hsh : Polynomial.shiftEquiv C p =
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k := by
    have hp := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
    conv_lhs => rw [hp]; simp [map_sum, map_mul, map_pow]
  have hX1_deg : ∀ k : ℕ, ((Polynomial.X + 1 : Polynomial C) ^ k).natDegree = k := fun k ↦ by
    rw [← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : C)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  have hcoeff_d : (Polynomial.shiftEquiv C p).coeff d = p.coeff d := by
    rw [hsh, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ]
    simp only [Polynomial.lcoeff_apply]
    have hlt : ∑ k ∈ Finset.range d,
        (Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k).coeff d = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := (Polynomial.X + 1 : Polynomial C) ^ k)
          (by rw [hX1_deg]; exact Finset.mem_range.mp hk), mul_zero]
    have hlead : ((Polynomial.X + 1 : Polynomial C) ^ d).coeff d = 1 := by
      have hm := (Polynomial.monic_X_add_C (1 : C)).pow d
      rw [Polynomial.C_1] at hm
      simpa [hX1_deg d] using hm.coeff_natDegree
    rw [hlt, zero_add, Polynomial.coeff_C_mul, hlead, mul_one]
  refine ⟨hcoeff_d, fun hd1 ↦ ?_⟩
  rw [hsh, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ]
  simp only [Polynomial.lcoeff_apply]
  have hd_split : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
  rw [hd_split, Finset.sum_range_succ, ← hd_split]
  have hlt : ∑ k ∈ Finset.range (d - 1),
      (Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k).coeff (d - 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (p := (Polynomial.X + 1 : Polynomial C) ^ k)
        (by rw [hX1_deg]; exact Finset.mem_range.mp hk), mul_zero]
  have hmid : ((Polynomial.X + 1 : Polynomial C) ^ (d - 1)).coeff (d - 1) = 1 := by
    have hm := (Polynomial.monic_X_add_C (1 : C)).pow (d - 1)
    rw [Polynomial.C_1] at hm
    simpa [hX1_deg (d - 1)] using hm.coeff_natDegree
  have htop : ((Polynomial.X + 1 : Polynomial C) ^ d).coeff (d - 1) = (d : C) := by
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (d - 1)]
    · simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow_self]
      rw [show d.choose (d - 1) = d by rw [Nat.choose_symm hd1]; simp, one_mul]
    · intro b _ hne
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_range.mpr (by omega))
  rw [hlt, zero_add, Polynomial.coeff_C_mul, hmid, mul_one, Polynomial.coeff_C_mul, htop,
    mul_comm (p.coeff d) (d : C), add_comm]

/-- **§4.7** (`\label{sub_original_9_3}`): General two-coefficient resonance identity at $\infty$:
if $B = H + B_1 x^{-1} + O(x^{-2})$, $c = \gamma(1 - q x^{-1} + O(x^{-2}))$, and
$\sigma(v) = c B v$ for a polynomial vector $v$ of degree $\le d$, then for $M = \gamma H$,
$M v_d = v_d$ and $(d + q) v_d = (M - I) v_{d-1} + \gamma B_1 v_d$; moreover any projection
$\Pi_1$ onto the $1$-eigenspace of $M$ killing $\mathrm{im}(M - I)$ satisfies
$(d + q) v_d = \gamma \Pi_1 (B_1 v_d)$. -/
theorem two_coeff_resonance_identity {C : Type*} [Field C] {n : ℕ}
    (v : Fin n → Polynomial C) (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ i, (v i).natDegree ≤ d)
    (B_mat : Matrix (Fin n) (Fin n) (RatFunc C)) (H B₁ : Matrix (Fin n) (Fin n) C)
    (hB_exp : ∀ i j, IsOrderMinusTwo (B_mat i j -
      (RatFunc.C (H i j) + RatFunc.C (B₁ i j) * (RatFunc.X : RatFunc C)⁻¹)))
    (c : RatFunc C) (γ q : C)
    (hc_exp : IsOrderMinusTwo (c -
      (RatFunc.C γ - RatFunc.C (γ * q) * (RatFunc.X : RatFunc C)⁻¹)))
    (hshift : (fun i ↦ shiftHom C (algebraMap (Polynomial C) (RatFunc C) (v i))) =
      c • Matrix.mulVec B_mat (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i))) :
    let v_d : Fin n → C := fun i ↦ (v i).coeff d
    let v_d1 : Fin n → C := fun i ↦ (v i).coeff (d - 1)
    let M : Matrix (Fin n) (Fin n) C := γ • H
    M *ᵥ v_d = v_d ∧
      ((d : C) + q) • v_d = (M - 1) *ᵥ v_d1 + γ • (B₁ *ᵥ v_d) ∧
      ∀ (Pi1 : (Fin n → C) →ₗ[C] (Fin n → C)),
        Pi1 ∘ₗ (Matrix.toLin' M - 1) = 0 →
        (∀ w : Fin n → C, Matrix.toLin' M w = w → Pi1 w = w) →
        ((d : C) + q) • v_d = γ • Pi1 (B₁ *ᵥ v_d) := by
  dsimp only
  let u : RatFunc C := (RatFunc.X : RatFunc C)⁻¹
  let vK : Fin n → RatFunc C := fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)
  let v_d : Fin n → C := fun i ↦ (v i).coeff d
  let v_d1 : Fin n → C := fun i ↦ (v i).coeff (d - 1)
  let M : Matrix (Fin n) (Fin n) C := γ • H
  have hu_mem : u ∈ inftySubring C :=
    mem_inftySubring.mpr (by rw [inftyValuation_X_inv]; exact WithZero.coe_le_coe.mpr (by decide))
  have hc_mem : ∀ a : C, RatFunc.C a ∈ inftySubring C := fun a ↦ by
    rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem a
  have hB_mem : ∀ i j, B_mat i j ∈ inftySubring C := fun i j ↦ by
    have h1 := add_mem (ce_mem_inftySubring_of_ord2 (hB_exp i j))
      (add_mem (hc_mem (H i j)) (mul_mem (hc_mem (B₁ i j)) hu_mem))
    simpa [u] using h1
  have hc_ring : c ∈ inftySubring C := by
    have h1 := add_mem (ce_mem_inftySubring_of_ord2 hc_exp)
      (sub_mem (hc_mem γ) (mul_mem (hc_mem (γ * q)) hu_mem))
    simpa [u] using h1
  have hv_exp : ∀ j,
      IsOrderMinusTwo (vK j * u ^ d - (RatFunc.C (v_d j) + RatFunc.C (v_d1 j) * u)) :=
    fun j ↦ by
      have h1 := ce_poly_mul_ord2 (v j) d (hdeg j)
      have hd0 : d ≠ 0 := by omega
      simpa [vK, v_d, v_d1, u, hd0] using h1
  have hrhs_exp : ∀ i, IsOrderMinusTwo (c * Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i -
      (RatFunc.C ((M *ᵥ v_d) i) +
        RatFunc.C ((M *ᵥ v_d1) i + γ * (B₁ *ᵥ v_d) i - q * (M *ᵥ v_d) i) * u)) := by
    intro i
    have hBv : IsOrderMinusTwo (Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i -
        (RatFunc.C ((H *ᵥ v_d) i) + RatFunc.C ((H *ᵥ v_d1 + B₁ *ᵥ v_d) i) * u)) := by
      have hsum : Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i -
          (RatFunc.C ((H *ᵥ v_d) i) + RatFunc.C ((H *ᵥ v_d1 + B₁ *ᵥ v_d) i) * u) =
          ∑ j : Fin n,
            (B_mat i j * (vK j * u ^ d - (RatFunc.C (v_d j) + RatFunc.C (v_d1 j) * u)) +
              (B_mat i j - (RatFunc.C (H i j) + RatFunc.C (B₁ i j) * u)) *
                (RatFunc.C (v_d j) + RatFunc.C (v_d1 j) * u) +
              RatFunc.C (B₁ i j * v_d1 j) * u ^ 2) := by
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, map_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_add, map_mul]
        ring
      rw [hsum]
      refine ce_isOrderMinusTwo_sum Finset.univ (fun j ↦ _) fun j _ ↦ ?_
      have hlead_mem : RatFunc.C (v_d j) + RatFunc.C (v_d1 j) * u ∈ inftySubring C :=
        add_mem (hc_mem _) (mul_mem (hc_mem _) hu_mem)
      exact ce_isOrderMinusTwo_add
        (ce_isOrderMinusTwo_add
          (ce_isOrderMinusTwo_mul (hB_mem i j) (hv_exp j))
          (by rw [mul_comm]; exact ce_isOrderMinusTwo_mul hlead_mem (hB_exp i j)))
        (ce_isOrderMinusTwo_C_sq (B₁ i j * v_d1 j))
    have hHv0 : (M *ᵥ v_d) i = γ * (H *ᵥ v_d) i := by simp [M, Matrix.smul_mulVec]
    have hHv1 : (M *ᵥ v_d1) i = γ * (H *ᵥ v_d1) i := by simp [M, Matrix.smul_mulVec]
    have hsplit : c * Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i -
        (RatFunc.C ((M *ᵥ v_d) i) +
          RatFunc.C ((M *ᵥ v_d1) i + γ * (B₁ *ᵥ v_d) i - q * (M *ᵥ v_d) i) * u) =
        c * (Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i -
          (RatFunc.C ((H *ᵥ v_d) i) + RatFunc.C ((H *ᵥ v_d1 + B₁ *ᵥ v_d) i) * u)) +
        (c - (RatFunc.C γ - RatFunc.C (γ * q) * u)) *
          (RatFunc.C ((H *ᵥ v_d) i) + RatFunc.C ((H *ᵥ v_d1 + B₁ *ᵥ v_d) i) * u) -
        RatFunc.C (γ * q * (H *ᵥ v_d1 + B₁ *ᵥ v_d) i) * u ^ 2 := by
      rw [hHv0, hHv1]
      simp only [Pi.add_apply, map_sub, map_add, map_mul]
      ring
    rw [hsplit]
    have ha_mem : RatFunc.C ((H *ᵥ v_d) i) +
        RatFunc.C ((H *ᵥ v_d1 + B₁ *ᵥ v_d) i) * u ∈ inftySubring C :=
      add_mem (hc_mem _) (mul_mem (hc_mem _) hu_mem)
    exact ce_isOrderMinusTwo_sub
      (ce_isOrderMinusTwo_add
        (ce_isOrderMinusTwo_mul hc_ring hBv)
        (by rw [mul_comm]; exact ce_isOrderMinusTwo_mul ha_mem hc_exp))
      (ce_isOrderMinusTwo_C_sq _)
  have hlhs_exp : ∀ i, IsOrderMinusTwo (shiftHom C (vK i) * u ^ d -
      (RatFunc.C (v_d i) + RatFunc.C ((d : C) * v_d i + v_d1 i) * u)) := fun i ↦ by
    have hdeg_sh : (Polynomial.shiftEquiv C (v i)).natDegree ≤ d :=
      ce_shiftEquiv_deg (v i) d (hdeg i)
    have h1 := ce_poly_mul_ord2 (Polynomial.shiftEquiv C (v i)) d hdeg_sh
    obtain ⟨htop, hsub⟩ := ce_shiftEquiv_coeffs (v i) d (hdeg i)
    rw [htop, hsub hd] at h1
    have hsh_eq : shiftHom C (vK i) =
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C (v i)) :=
      shiftHom_algebraMap (v i)
    have hd0 : d ≠ 0 := by omega
    rw [hsh_eq]
    simpa [v_d, v_d1, u, hd0] using h1
  have hcmp : ∀ i, v_d i = (M *ᵥ v_d) i ∧
      (d : C) * v_d i + v_d1 i = (M *ᵥ v_d1) i + γ * (B₁ *ᵥ v_d) i - q * (M *ᵥ v_d) i := by
    intro i
    have heq_i : shiftHom C (vK i) * u ^ d =
        c * Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i := by
      have hi := congrFun hshift i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]
      have hmul : Matrix.mulVec B_mat (fun j ↦ vK j * u ^ d) i =
          u ^ d * Matrix.mulVec B_mat vK i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]
      ring
    have hdiff := ce_isOrderMinusTwo_sub (hrhs_exp i) (hlhs_exp i)
    rw [← heq_i] at hdiff
    have hclean : (shiftHom C (vK i) * u ^ d -
        (RatFunc.C ((M *ᵥ v_d) i) +
          RatFunc.C ((M *ᵥ v_d1) i + γ * (B₁ *ᵥ v_d) i - q * (M *ᵥ v_d) i) * u)) -
        (shiftHom C (vK i) * u ^ d -
          (RatFunc.C (v_d i) + RatFunc.C ((d : C) * v_d i + v_d1 i) * u)) =
        RatFunc.C (v_d i - (M *ᵥ v_d) i) +
          RatFunc.C ((d : C) * v_d i + v_d1 i -
            ((M *ᵥ v_d1) i + γ * (B₁ *ᵥ v_d) i - q * (M *ᵥ v_d) i)) * u := by
      simp only [map_sub]
      ring
    rw [hclean] at hdiff
    obtain ⟨h0, h1⟩ := ce_eq_zero_of_ord2 hdiff
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  have hMd : M *ᵥ v_d = v_d := funext fun i ↦ (hcmp i).1.symm
  have hres : ((d : C) + q) • v_d = (M - 1) *ᵥ v_d1 + γ • (B₁ *ᵥ v_d) := by
    ext i
    have h1 := (hcmp i).1
    have h2 := (hcmp i).2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply]
    dsimp only [M] at h1 h2 ⊢
    linear_combination h2 + q * h1
  refine ⟨hMd, hres, fun Pi1 hkill hfix ↦ ?_⟩
  have hMd' : (γ • H) *ᵥ v_d = v_d := hMd
  have hres' : ((d : C) + q) • v_d = (γ • H - 1) *ᵥ v_d1 + γ • (B₁ *ᵥ v_d) := hres
  have hPi_d : Pi1 v_d = v_d := hfix v_d (by rw [Matrix.toLin'_apply]; exact hMd')
  have hPi_kill : Pi1 ((γ • H - 1) *ᵥ v_d1) = 0 := by
    have h0 := LinearMap.congr_fun hkill v_d1
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.sub_apply,
      one_apply_eq_self, Matrix.toLin'_apply] at h0
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using h0
  calc ((d : C) + q) • v_d
      = ((d : C) + q) • Pi1 v_d := by rw [hPi_d]
    _ = Pi1 (((d : C) + q) • v_d) := (Pi1.map_smul _ _).symm
    _ = Pi1 ((γ • H - 1) *ᵥ v_d1 + γ • (B₁ *ᵥ v_d)) := by rw [hres']
    _ = Pi1 ((γ • H - 1) *ᵥ v_d1) + γ • Pi1 (B₁ *ᵥ v_d) := by rw [map_add, map_smul]
    _ = γ • Pi1 (B₁ *ᵥ v_d) := by rw [hPi_kill, zero_add]

end

end Papers.arxiv_2611_11397
