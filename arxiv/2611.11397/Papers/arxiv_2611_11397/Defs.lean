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

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.RatFunc.Valuation
public import PaperLib.RingTheory.DifferenceRing.PicardVessiot
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Core Definitions for the Difference Inverse Problem over $C(x)$

This module defines the standing difference-algebraic and local-analytic primitives used
throughout the formalization of Ruyong Feng's *Inverse problem in difference Galois theory*:
- the shift automorphism $\sigma(f(x)) = f(x + 1)$ on $K = C(x)$ (`shiftAut`, `shiftHom`);
- finite evaluation, regularity subalgebras $\mathcal{O}_s = C[x]_{(x - s)}$, and discrete
  valuations $\nu_s = \mathrm{ord}_{x = s}$ (`HasNoPoleAt`, `localRingAt`, `localEvalHom`,
  `orderAt`);
- the finite singularity set $\mathcal{P}(A)$ (`poleSet`) and coefficient group $T_A$
  (`coeffGroupHopfIdeal`) of a matrix $A \in \mathrm{GL}_n(K)$;
- vanishing of the first-order term at infinity $A(x) = h + O(x^{-2})$
  (`inftySubring`, `IsOrderMinusTwo`, `HasZeroFirstJetAtInfty`);
- rational difference-invariant lines and the rigidity hypothesis (`liftSubgroupPoint`,
  `shiftTensor`, `IsRationalDifferenceInvariantLine`, `IsRigidityHypothesis`).
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open scoped TensorProduct

/-! ### Standing Shift Automorphism on $K = C(x)$ -/

/-- The shift $C$-algebra automorphism $\sigma(f(x)) = f(x + 1)$ on $K = C(x)$. -/
noncomputable def shiftAut (C : Type*) [Field C] : RatFunc C ≃ₐ[C] RatFunc C :=
  RatFunc.translationAut (1 : C)

theorem shiftAut_def (C : Type*) [Field C] :
    shiftAut C = RatFunc.translationAut (1 : C) := by rfl

@[simp]
theorem shiftAut_X (C : Type*) [Field C] :
    shiftAut C (RatFunc.X : RatFunc C) = RatFunc.X + 1 := by
  rw [shiftAut_def, RatFunc.translationAut_X, map_one]

@[simp]
theorem shiftAut_C (C : Type*) [Field C] (c : C) :
    shiftAut C (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (shiftAut C).commutes c

/-- The shift ring endomorphism $\sigma : C(x) \to C(x)$. -/
noncomputable def shiftHom (C : Type*) [Field C] : RatFunc C →+* RatFunc C :=
  (shiftAut C).toRingHom

theorem shiftHom_def (C : Type*) [Field C] :
    shiftHom C = (shiftAut C).toRingHom := by rfl

@[simp]
theorem shiftHom_apply (C : Type*) [Field C] (f : RatFunc C) :
    shiftHom C f = shiftAut C f := by rfl

theorem shiftHom_X (C : Type*) [Field C] :
    shiftHom C (RatFunc.X : RatFunc C) = RatFunc.X + 1 :=
  shiftAut_X C

theorem shiftHom_C (C : Type*) [Field C] (c : C) :
    shiftHom C (RatFunc.C c) = RatFunc.C c :=
  shiftAut_C C c

/-! ### Finite Regularity, Local Rings $\mathcal{O}_s$, and Order $\nu_s$ -/

/-- `HasNoPoleAt s f` asserts that `s : C` is not a root of the reduced denominator of `f`. -/
def HasNoPoleAt {C : Type*} [Field C] (s : C) (f : RatFunc C) : Prop :=
  f.denom.eval s ≠ 0

theorem hasNoPoleAt_def {C : Type*} [Field C] (s : C) (f : RatFunc C) :
    HasNoPoleAt s f = (f.denom.eval s ≠ 0) := by rfl

@[simp]
theorem hasNoPoleAt_iff {C : Type*} [Field C] {s : C} {f : RatFunc C} :
    HasNoPoleAt s f ↔ f.denom.eval s ≠ 0 := Iff.rfl

theorem hasNoPoleAt_C {C : Type*} [Field C] (s c : C) :
    HasNoPoleAt s (RatFunc.C c) := by
  rw [hasNoPoleAt_iff, RatFunc.denom_C]
  simp

theorem hasNoPoleAt_zero {C : Type*} [Field C] (s : C) :
    HasNoPoleAt s (0 : RatFunc C) := by
  rw [hasNoPoleAt_iff, RatFunc.denom_zero]
  simp

theorem hasNoPoleAt_one {C : Type*} [Field C] (s : C) :
    HasNoPoleAt s (1 : RatFunc C) := by
  rw [hasNoPoleAt_iff, RatFunc.denom_one]
  simp

theorem hasNoPoleAt_algebraMap {C : Type*} [Field C] (s : C) (p : Polynomial C) :
    HasNoPoleAt s (algebraMap (Polynomial C) (RatFunc C) p) := by
  rw [hasNoPoleAt_iff, RatFunc.denom_algebraMap]
  simp

theorem hasNoPoleAt_div {C : Type*} [Field C] {s : C} (p q : Polynomial C)
    (hq : q.eval s ≠ 0) :
    HasNoPoleAt s (algebraMap (Polynomial C) (RatFunc C) p /
      algebraMap (Polynomial C) (RatFunc C) q) := by
  intro h0
  apply hq
  obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p q
  rw [hr, Polynomial.eval_mul, h0, zero_mul]

theorem hasNoPoleAt_add {C : Type*} [Field C] {s : C} {f g : RatFunc C}
    (hf : HasNoPoleAt s f) (hg : HasNoPoleAt s g) :
    HasNoPoleAt s (f + g) := by
  intro h0
  apply mul_ne_zero hf hg
  obtain ⟨r, hr⟩ := RatFunc.denom_add_dvd f g
  rw [← Polynomial.eval_mul, hr, Polynomial.eval_mul, h0, zero_mul]

theorem hasNoPoleAt_mul {C : Type*} [Field C] {s : C} {f g : RatFunc C}
    (hf : HasNoPoleAt s f) (hg : HasNoPoleAt s g) :
    HasNoPoleAt s (f * g) := by
  intro h0
  apply mul_ne_zero hf hg
  obtain ⟨r, hr⟩ := RatFunc.denom_mul_dvd f g
  rw [← Polynomial.eval_mul, hr, Polynomial.eval_mul, h0, zero_mul]

theorem hasNoPoleAt_neg {C : Type*} [Field C] {s : C} {f : RatFunc C}
    (hf : HasNoPoleAt s f) : HasNoPoleAt s (-f) := by
  rw [← neg_one_mul, ← map_one RatFunc.C, ← map_neg RatFunc.C]
  exact hasNoPoleAt_mul (hasNoPoleAt_C s (-1)) hf

theorem hasNoPoleAt_sub {C : Type*} [Field C] {s : C} {f g : RatFunc C}
    (hf : HasNoPoleAt s f) (hg : HasNoPoleAt s g) :
    HasNoPoleAt s (f - g) := by
  rw [sub_eq_add_neg]
  exact hasNoPoleAt_add hf (hasNoPoleAt_neg hg)

/-- The local subalgebra $\mathcal{O}_s = C[x]_{(x - s)} \subset C(x)$ of rational functions
regular at $s \in C$. -/
def localRingAt (C : Type*) [Field C] (s : C) : Subalgebra C (RatFunc C) where
  carrier := {f : RatFunc C | HasNoPoleAt s f}
  mul_mem' := hasNoPoleAt_mul
  one_mem' := hasNoPoleAt_one s
  add_mem' := hasNoPoleAt_add
  zero_mem' := hasNoPoleAt_zero s
  algebraMap_mem' c := by
    change HasNoPoleAt s (algebraMap C (RatFunc C) c)
    rw [RatFunc.algebraMap_eq_C]
    exact hasNoPoleAt_C s c

@[simp]
theorem mem_localRingAt {C : Type*} [Field C] {s : C} {f : RatFunc C} :
    f ∈ localRingAt C s ↔ HasNoPoleAt s f := Iff.rfl

private lemma ratFunc_cross_mul {C : Type*} [Field C] (f g : RatFunc C) :
    (f * g).num * (f.denom * g.denom) = (f * g).denom * (f.num * g.num) := by
  have hf0 : algebraMap (Polynomial C) (RatFunc C) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hg0 : algebraMap (Polynomial C) (RatFunc C) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hfg0 : algebraMap (Polynomial C) (RatFunc C) (f * g).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (f * g))
  apply RatFunc.algebraMap_injective C
  have h1 : algebraMap (Polynomial C) (RatFunc C) (f * g).num /
      algebraMap (Polynomial C) (RatFunc C) (f * g).denom =
      (algebraMap (Polynomial C) (RatFunc C) f.num /
        algebraMap (Polynomial C) (RatFunc C) f.denom) *
        (algebraMap (Polynomial C) (RatFunc C) g.num /
          algebraMap (Polynomial C) (RatFunc C) g.denom) := by
    rw [RatFunc.num_div_denom, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [div_mul_div_comm, div_eq_div_iff hfg0 (mul_ne_zero hf0 hg0)] at h1
  simp only [map_mul]
  linear_combination h1

private lemma ratFunc_cross_add {C : Type*} [Field C] (f g : RatFunc C) :
    (f + g).num * (f.denom * g.denom) =
      (f + g).denom * (f.num * g.denom + g.num * f.denom) := by
  have hf0 : algebraMap (Polynomial C) (RatFunc C) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hg0 : algebraMap (Polynomial C) (RatFunc C) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hfg0 : algebraMap (Polynomial C) (RatFunc C) (f + g).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (f + g))
  apply RatFunc.algebraMap_injective C
  have h1 : algebraMap (Polynomial C) (RatFunc C) (f + g).num /
      algebraMap (Polynomial C) (RatFunc C) (f + g).denom =
      algebraMap (Polynomial C) (RatFunc C) f.num /
        algebraMap (Polynomial C) (RatFunc C) f.denom +
        algebraMap (Polynomial C) (RatFunc C) g.num /
          algebraMap (Polynomial C) (RatFunc C) g.denom := by
    rw [RatFunc.num_div_denom, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [div_add_div _ _ hf0 hg0, div_eq_div_iff hfg0 (mul_ne_zero hf0 hg0)] at h1
  simp only [map_add, map_mul]
  linear_combination h1

/-- Evaluation at $s \in C$ as a $C$-algebra homomorphism $\mathcal{O}_s \to_C C$. -/
noncomputable def localEvalHom {C : Type*} [Field C] (s : C) : localRingAt C s →ₐ[C] C where
  toFun f := f.1.num.eval s / f.1.denom.eval s
  map_one' := by simp [RatFunc.num_one, RatFunc.denom_one]
  map_mul' f g := by
    change (f.1 * g.1).num.eval s / (f.1 * g.1).denom.eval s =
      (f.1.num.eval s / f.1.denom.eval s) * (g.1.num.eval s / g.1.denom.eval s)
    have hf : f.1.denom.eval s ≠ 0 := f.2
    have hg : g.1.denom.eval s ≠ 0 := g.2
    have hfg : (f.1 * g.1).denom.eval s ≠ 0 := mul_mem f.2 g.2
    have hev := congrArg (Polynomial.eval s) (ratFunc_cross_mul f.1 g.1)
    simp only [Polynomial.eval_mul] at hev
    rw [div_mul_div_comm, div_eq_div_iff hfg (mul_ne_zero hf hg)]
    linear_combination hev
  map_zero' := by simp [RatFunc.num_zero, RatFunc.denom_zero]
  map_add' f g := by
    change (f.1 + g.1).num.eval s / (f.1 + g.1).denom.eval s =
      (f.1.num.eval s / f.1.denom.eval s) + (g.1.num.eval s / g.1.denom.eval s)
    have hf : f.1.denom.eval s ≠ 0 := f.2
    have hg : g.1.denom.eval s ≠ 0 := g.2
    have hfg : (f.1 + g.1).denom.eval s ≠ 0 := add_mem f.2 g.2
    have hev := congrArg (Polynomial.eval s) (ratFunc_cross_add f.1 g.1)
    simp only [Polynomial.eval_mul, Polynomial.eval_add] at hev
    rw [div_add_div _ _ hf hg, div_eq_div_iff hfg (mul_ne_zero hf hg)]
    linear_combination hev
  commutes' c := by
    change (algebraMap C (RatFunc C) c).num.eval s /
      (algebraMap C (RatFunc C) c).denom.eval s = c
    rw [RatFunc.algebraMap_eq_C, RatFunc.num_C, RatFunc.denom_C]
    simp

@[simp]
theorem localEvalHom_apply {C : Type*} [Field C] (s : C) (f : localRingAt C s) :
    localEvalHom s f = f.1.num.eval s / f.1.denom.eval s := by rfl

/-- The discrete order $\nu_s(f) = \mathrm{ord}_{x = s}(f) \in \mathbb{Z} \cup \{+\infty\}$
of a rational function at $s \in C$. -/
noncomputable def orderAt {C : Type*} [Field C] (s : C) (f : RatFunc C) : WithTop ℤ := by
  classical
  exact if f = 0 then (⊤ : WithTop ℤ)
    else (((f.num.rootMultiplicity s : ℤ) - (f.denom.rootMultiplicity s : ℤ) : ℤ) : WithTop ℤ)

theorem orderAt_def {C : Type*} [Field C] (s : C) (f : RatFunc C) :
    orderAt s f =
      let _ := Classical.decEq (RatFunc C)
      if f = 0 then (⊤ : WithTop ℤ)
      else (((f.num.rootMultiplicity s : ℤ) - (f.denom.rootMultiplicity s : ℤ) : ℤ) :
        WithTop ℤ) := by rfl

@[simp]
theorem orderAt_zero {C : Type*} [Field C] (s : C) :
    orderAt s (0 : RatFunc C) = ⊤ := by
  classical
  rw [orderAt_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

theorem orderAt_of_ne_zero {C : Type*} [Field C] (s : C) {f : RatFunc C} (hf : f ≠ 0) :
    orderAt s f =
      (((f.num.rootMultiplicity s : ℤ) - (f.denom.rootMultiplicity s : ℤ) : ℤ) :
        WithTop ℤ) := by
  classical
  rw [orderAt_def, ite_eq_right_iff.mpr (fun h ↦ (hf h).elim)]

@[simp]
theorem orderAt_eq_top_iff {C : Type*} [Field C] {s : C} {f : RatFunc C} :
    orderAt s f = ⊤ ↔ f = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · simp [orderAt_of_ne_zero s hf, hf]

/-! ### Finite Singularity Set $\mathcal{P}(A)$ and Coefficient Group $T_A$ -/

/-- The finite singularity set $\mathcal{P}(A)$ of $A \in \mathrm{GL}_n(C(x))$, consisting of
all $s \in C$ where some entry of $A$ or $A^{-1}$ has a pole. -/
noncomputable def poleSet {C : Type*} [Field C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) : Finset C := by
  classical
  exact Finset.univ.biUnion fun ij : Fin n × Fin n ↦
    ((A : Matrix (Fin n) (Fin n) (RatFunc C)) ij.1 ij.2).denom.roots.toFinset ∪
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) ij.1 ij.2).denom.roots.toFinset

theorem mem_poleSet_iff {C : Type*} [Field C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) (s : C) :
    s ∈ poleSet A ↔
      ∃ i j : Fin n,
        ¬ HasNoPoleAt s ((A : Matrix (Fin n) (Fin n) (RatFunc C)) i j) ∨
        ¬ HasNoPoleAt s ((↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) i j) := by
  classical
  simp only [poleSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Multiset.mem_toFinset, Polynomial.mem_roots, ne_eq, RatFunc.denom_ne_zero, not_false_eq_true,
    Polynomial.IsRoot.def, hasNoPoleAt_iff, not_not, Prod.exists]

/-- The coefficient group $T_A$ of $A \in \mathrm{GL}_n(C(x))$, defined as the smallest closed
$C$-subgroup of $\mathrm{GL}_n$ (corresponding to the largest Hopf ideal $I$) such that
$A \in T_A(C(x))$. -/
noncomputable def coeffGroupHopfIdeal {C : Type u} [Field C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
    TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) :=
  sSup {I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) |
    (TauCeti.GeneralLinear.pointsMulEquiv n).symm A ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))}

theorem coeffGroupHopfIdeal_def {C : Type u} [Field C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
    coeffGroupHopfIdeal A =
      sSup {I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) |
        (TauCeti.GeneralLinear.pointsMulEquiv n).symm A ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
            (CommAlgCat.of C (RatFunc C))} := by rfl

theorem mem_quotientPointsSubgroup_coeffGroupHopfIdeal {C : Type u} [Field C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
    (TauCeti.GeneralLinear.pointsMulEquiv n).symm A ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) (coeffGroupHopfIdeal A)
        (CommAlgCat.of C (RatFunc C)) := by
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro h hh
  rw [coeffGroupHopfIdeal_def, TauCeti.HopfIdeal.mem_sSup] at hh
  obtain ⟨f, hf_mem, rfl⟩ := hh
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hI : (TauCeti.GeneralLinear.pointsMulEquiv n).symm A ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I.1 (CommAlgCat.of C (RatFunc C)) :=
    I.2
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hI
  exact hI (f I) (hf_mem I)

theorem le_coeffGroupHopfIdeal_of_mem {C : Type u} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)}
    {I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)}
    (hI : (TauCeti.GeneralLinear.pointsMulEquiv n).symm A ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))) :
    I ≤ coeffGroupHopfIdeal A :=
  le_sSup hI

/-! ### Behavior at Infinity: $\mathcal{O}_\infty$ and Vanishing First Jet $h + O(x^{-2})$ -/

/-- The subalgebra $\mathcal{O}_\infty \subset C(x)$ of rational functions regular at $\infty$
(i.e. with `RatFunc.inftyValuation C f ≤ 1`). -/
noncomputable def inftySubring (C : Type*) [Field C] : Subalgebra C (RatFunc C) :=
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  { (RatFunc.inftyValuation C).valuationSubring with
    algebraMap_mem' := fun c ↦ by
      change @RatFunc.inftyValuation C _ (Classical.decEq _) (algebraMap C (RatFunc C) c) ≤ 1
      rw [RatFunc.algebraMap_eq_C]
      by_cases hc : c = 0
      · simp [hc]
      · exact le_of_eq (@RatFunc.inftyValuation.C _ _ (Classical.decEq _) c hc) }

@[simp]
theorem mem_inftySubring {C : Type*} [Field C] {f : RatFunc C} :
    f ∈ inftySubring C ↔
      @RatFunc.inftyValuation C _ (Classical.decEq _) f ≤ 1 := Iff.rfl

/-- `IsOrderMinusTwo f` holds when $f = O(x^{-2})$ at $\infty$, i.e. $v_\infty(f) \le e^{-2}$. -/
def IsOrderMinusTwo {C : Type*} [Field C] (f : RatFunc C) : Prop :=
  @RatFunc.inftyValuation C _ (Classical.decEq _) f ≤
    WithZero.coe (Multiplicative.ofAdd (-2 : ℤ))

theorem isOrderMinusTwo_def {C : Type*} [Field C] (f : RatFunc C) :
    IsOrderMinusTwo f =
      (@RatFunc.inftyValuation C _ (Classical.decEq _) f ≤
        WithZero.coe (Multiplicative.ofAdd (-2 : ℤ))) := by rfl

@[simp]
theorem isOrderMinusTwo_iff {C : Type*} [Field C] {f : RatFunc C} :
    IsOrderMinusTwo f ↔
      @RatFunc.inftyValuation C _ (Classical.decEq _) f ≤
        WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := Iff.rfl

theorem isOrderMinusTwo_zero {C : Type*} [Field C] :
    IsOrderMinusTwo (0 : RatFunc C) := by
  simp [isOrderMinusTwo_iff]

theorem isOrderMinusTwo_iff_zero_or_intDegree_le {C : Type*} [Field C] {f : RatFunc C} :
    IsOrderMinusTwo f ↔ f = 0 ∨ f.intDegree ≤ -2 := by
  rw [isOrderMinusTwo_iff]
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, false_or, RatFunc.inftyValuation_apply,
      @RatFunc.inftyValuation_of_ne_zero _ _ (Classical.decEq _) f hf]
    exact WithZero.coe_le_coe

/-- `HasZeroFirstJetAtInfty A h` asserts that $A(x) = h + O(x^{-2})$ entrywise at $\infty$. -/
def HasZeroFirstJetAtInfty {C : Type*} [Field C] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc C)) (h : Matrix (Fin m) (Fin m) C) : Prop :=
  ∀ i j : Fin m, IsOrderMinusTwo (A i j - RatFunc.C (h i j))

theorem hasZeroFirstJetAtInfty_def {C : Type*} [Field C] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc C)) (h : Matrix (Fin m) (Fin m) C) :
    HasZeroFirstJetAtInfty A h =
      (∀ i j : Fin m, IsOrderMinusTwo (A i j - RatFunc.C (h i j))) := by rfl

@[simp]
theorem hasZeroFirstJetAtInfty_iff {C : Type*} [Field C] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (RatFunc C)} {h : Matrix (Fin m) (Fin m) C} :
    HasZeroFirstJetAtInfty A h ↔
      ∀ i j : Fin m, IsOrderMinusTwo (A i j - RatFunc.C (h i j)) := Iff.rfl

/-! ### Rational Difference-Invariant Lines and Rigidity Hypothesis -/

/-- Lift an $S$-point of the closed subgroup $G = V(I) \subseteq \mathrm{GL}_n$ to a point of
the quotient coordinate Hopf algebra $C[\mathrm{GL}_n] / I$. -/
noncomputable def liftSubgroupPoint {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {S : CommAlgCat.{u} C}
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S) :
    WithConv ((TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) →ₐ[C] S) :=
  TauCeti.CommHopfAlgCat.liftQuotientPoint
    (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S A.1
    (fun h hh ↦ (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp A.2 h hh)

theorem liftSubgroupPoint_def {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {S : CommAlgCat.{u} C}
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S) :
    liftSubgroupPoint I A =
      TauCeti.CommHopfAlgCat.liftQuotientPoint
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S A.1
        (fun h hh ↦
          (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp A.2 h hh) := by
  rfl

@[simp]
theorem quotientPointsHom_liftSubgroupPoint {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {S : CommAlgCat.{u} C}
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S) :
    TauCeti.CommHopfAlgCat.quotientPointsHom
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S (liftSubgroupPoint I A) = A.1 := by
  rw [liftSubgroupPoint_def]
  exact TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint _ _ _ _ _

/-- The $\sigma$-semilinear automorphism $\sigma \otimes \mathrm{id}_V$ on
$V_K = K \otimes_C V$. -/
noncomputable def shiftTensor (C : Type*) [Field C] (V : Type*) [AddCommGroup V] [Module C V] :
    (RatFunc C ⊗[C] V) ≃ₗ[C] (RatFunc C ⊗[C] V) :=
  (shiftAut C).toLinearEquiv.rTensor V

theorem shiftTensor_def (C : Type*) [Field C] (V : Type*) [AddCommGroup V] [Module C V] :
    shiftTensor C V = (shiftAut C).toLinearEquiv.rTensor V := by rfl

@[simp]
theorem shiftTensor_tmul {C : Type*} [Field C] {V : Type*} [AddCommGroup V] [Module C V]
    (f : RatFunc C) (v : V) :
    shiftTensor C V (f ⊗ₜ[C] v) = shiftAut C f ⊗ₜ[C] v := by rfl

/-- Given a closed subgroup $G \subseteq \mathrm{GL}_n$ cut out by `I`, a finite-dimensional
algebraic representation `V` of $G$, and a point $A \in G(K)$, `IsRationalDifferenceInvariantLine`
asserts that a $1$-dimensional $K$-subspace $L \subseteq K \otimes_C V$ is preserved by
$\Phi_\rho = \rho(A)^{-1} \sigma$. -/
def IsRationalDifferenceInvariantLine {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (V : Type u) [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (L : Submodule (RatFunc C) (RatFunc C ⊗[C] V)) : Prop :=
  Module.finrank (RatFunc C) L = 1 ∧
    ∀ v ∈ L, (TauCeti.Comodule.pointsAction V (liftSubgroupPoint I A)).symm
      (shiftTensor C V v) ∈ L

theorem isRationalDifferenceInvariantLine_def {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (V : Type u) [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (L : Submodule (RatFunc C) (RatFunc C ⊗[C] V)) :
    IsRationalDifferenceInvariantLine I A V L =
      (Module.finrank (RatFunc C) L = 1 ∧
        ∀ v ∈ L, (TauCeti.Comodule.pointsAction V (liftSubgroupPoint I A)).symm
          (shiftTensor C V v) ∈ L) := by rfl

@[simp]
theorem isRationalDifferenceInvariantLine_iff {C : Type u} [Field C] {n : ℕ}
    {I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)}
    {A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))}
    {V : Type u} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    {L : Submodule (RatFunc C) (RatFunc C ⊗[C] V)} :
    IsRationalDifferenceInvariantLine I A V L ↔
      Module.finrank (RatFunc C) L = 1 ∧
        ∀ v ∈ L, (TauCeti.Comodule.pointsAction V (liftSubgroupPoint I A)).symm
          (shiftTensor C V v) ∈ L := Iff.rfl

/-- The rigidity hypothesis (2.3): $A(x) = h + O(x^{-2})$ for a semisimple $h \in G(C)$,
together with $1 \notin \mathrm{span}_{\mathbb{Q}} \mathcal{P}(A)$. -/
def IsRigidityHypothesis {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))) : Prop :=
  ∃ h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C),
    TauCeti.HopfAlgebra.IsSemisimplePoint (liftSubgroupPoint I h) ∧
      HasZeroFirstJetAtInfty
        (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C))
        (TauCeti.GeneralLinear.pointsMulEquiv n h.1 : Matrix (Fin n) (Fin n) C) ∧
      (1 : C) ∉ Submodule.span ℚ
        ((poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A.1) : Finset C) : Set C)

theorem isRigidityHypothesis_def {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))) :
    IsRigidityHypothesis I A =
      (∃ h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C),
        TauCeti.HopfAlgebra.IsSemisimplePoint (liftSubgroupPoint I h) ∧
          HasZeroFirstJetAtInfty
            (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C))
            (TauCeti.GeneralLinear.pointsMulEquiv n h.1 : Matrix (Fin n) (Fin n) C) ∧
          (1 : C) ∉ Submodule.span ℚ
            ((poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A.1) : Finset C) : Set C)) := by rfl

@[simp]
theorem isRigidityHypothesis_iff {C : Type u} [Field C] [CharZero C] {n : ℕ}
    {I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)}
    {A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))} :
    IsRigidityHypothesis I A ↔
      ∃ h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C),
        TauCeti.HopfAlgebra.IsSemisimplePoint (liftSubgroupPoint I h) ∧
          HasZeroFirstJetAtInfty
            (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C))
            (TauCeti.GeneralLinear.pointsMulEquiv n h.1 : Matrix (Fin n) (Fin n) C) ∧
          (1 : C) ∉ Submodule.span ℚ
            ((poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A.1) : Finset C) : Set C) :=
  Iff.rfl

end

end Papers.arxiv_2611_11397
