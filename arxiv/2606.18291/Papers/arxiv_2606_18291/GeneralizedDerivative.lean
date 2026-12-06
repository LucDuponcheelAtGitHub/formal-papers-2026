module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Lopez, Hector Carmenate, Jyrko
   Correa-Morris, "A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics",
   arXiv:2606.18291, https://arxiv.org/abs/2606.18291. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Generalized Local Derivative and Operational Properties

Formalizes the generalized local derivative $G_T^\alpha f$ of order $\alpha > 0$ on an interval
$I \subseteq \mathbb{R}$ with positive kernel $T(t, \alpha)$, together with its comparison
theorems to ordinary (iterated) derivatives, algebraic calculus rules, power laws, and bridge to
Khalil's conformable fractional derivative.

## Main declarations

* `genDiffQuot`, `genDerivFilter`, `HasGenDerivWithinAt`, `GenDifferentiableWithinAt`,
  `genDerivWithin`: generalized finite-difference quotient of order $\lceil\alpha\rceil$,
  interior/one-sided endpoint limit filter, differentiability predicate, and totalized derivative.
* `HigherDifferentiableWithinAt`, `HasHigherDerivWithinAt`,
  `hasGenDerivWithinAt_of_hasHigherDerivWithinAt`, `hasGenDerivWithinAt_iff_hasDerivWithinAt`:
  pointwise higher-order differentiability on intervals, Peano-Taylor finite-difference bridge, and
  order-$(0, 1]$ equivalence with ordinary differentiation (including at interval endpoints).
* `hasGenDerivWithinAt_linear_comb`, `hasGenDerivWithinAt_mul`, `hasGenDerivWithinAt_div`,
  `hasGenDerivWithinAt_const`, `hasGenDerivWithinAt_rpow`, `hasGenDerivWithinAt_rpow_nat_lt`,
  `hasGenDerivWithinAt_zpow_neg`: linearity, product rule, quotient rule, constant rule, and
  Gamma-function power laws.
* `hasGenDerivWithinAt_conformable_iff`, `genDerivWithin_conformable_eq`: equivalence with
  `HasConformableDerivAt` and `conformableDeriv` for $T(t, \alpha) = t^{1 - \alpha}$ on
  $(0, \infty)$.

## Source correspondence

Corresponds to Section 2 of Lopez, Carmenate, and Correa-Morris,
*A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics*, `arXiv:2606.18291`:
* `\label{d:g0}`: `genDiffQuot`, `genDerivFilter`, `HasGenDerivWithinAt`,
  `GenDifferentiableWithinAt`, `genDerivWithin`.
* `\label{t:comp}` (1)–(2): `hasGenDerivWithinAt_of_hasHigherDerivWithinAt`,
  `genDerivWithin_eq_mul_iteratedDerivWithin`, `hasGenDerivWithinAt_iff_hasDerivWithinAt`,
  `genDifferentiableWithinAt_iff_differentiableWithinAt`, `genDerivWithin_eq_mul_derivWithin`.
* `\label{t:prop}` (1)–(6): `hasGenDerivWithinAt_linear_comb`, `genDerivWithin_linear_comb`,
  `hasGenDerivWithinAt_mul`, `genDerivWithin_mul`, `hasGenDerivWithinAt_div`,
  `genDerivWithin_div`, `hasGenDerivWithinAt_const`, `genDerivWithin_const`,
  `hasGenDerivWithinAt_rpow`, `hasGenDerivWithinAt_rpow_nat_lt`, `genDerivWithin_rpow_eq_div`,
  `hasGenDerivWithinAt_zpow_neg`, `hasGenDerivWithinAt_rpow_neg_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter Set Finset
open scoped Topology ContDiff

/-! ### 1. Generalized Difference Quotient and Endpoint Filter -/

section Defs

/-- Generalized finite-difference quotient of order `α` for `f : ℝ → ℝ` with kernel `T` at
point `t` and step `h`, given by
`(∑ k ∈ range (⌈α⌉₊ + 1), (-1)^k * choose ⌈α⌉₊ k * f (t - k * h * T t α)) / h ^ ⌈α⌉₊`. -/
noncomputable def genDiffQuot (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (⌈α⌉₊ + 1),
    (-1 : ℝ) ^ k * ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) * f (t - (k : ℝ) * h * T t α)) / h ^ ⌈α⌉₊

/-- Definitional unfolding formula for `genDiffQuot`. -/
theorem genDiffQuot_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (t h : ℝ) :
    genDiffQuot T α f t h =
      (∑ k ∈ Finset.range (⌈α⌉₊ + 1),
        (-1 : ℝ) ^ k * ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) * f (t - (k : ℝ) * h * T t α)) /
        h ^ ⌈α⌉₊ := by
  rfl

/-- Pointwise evaluation formula for `genDiffQuot`. -/
@[simp, grind =]
theorem genDiffQuot_apply (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (t h : ℝ) :
    genDiffQuot T α f t h =
      (∑ k ∈ Finset.range (⌈α⌉₊ + 1),
        (-1 : ℝ) ^ k * ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) * f (t - (k : ℝ) * h * T t α)) /
        h ^ ⌈α⌉₊ := by
  rfl

/-- Step-size limit filter for the generalized derivative on an interval `I` at `t`:
`𝓝[<] 0` when `t = min I`, `𝓝[>] 0` when `t = max I` (and not `min I`), and `𝓝[≠] 0` in
the interior. -/
noncomputable def genDerivFilter (I : Set ℝ) (t : ℝ) : Filter ℝ := by
  classical
  exact if IsLeast I t then 𝓝[<] 0
  else if IsGreatest I t then 𝓝[>] 0
  else 𝓝[≠] 0

/-- Definitional characterization of `genDerivFilter`. -/
theorem genDerivFilter_def (I : Set ℝ) (t : ℝ)
    [Decidable (IsLeast I t)] [Decidable (IsGreatest I t)] :
    genDerivFilter I t =
      if IsLeast I t then 𝓝[<] 0
      else if IsGreatest I t then 𝓝[>] 0
      else 𝓝[≠] 0 := by
  classical
  unfold genDerivFilter
  exact ite_congr (propext Iff.rfl) (fun _ ↦ rfl)
    (fun _ ↦ ite_congr (propext Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- At the minimum of `I`, `genDerivFilter I t` is the left-hand limit `𝓝[<] 0`. -/
theorem genDerivFilter_of_isLeast {I : Set ℝ} {t : ℝ} (ht : IsLeast I t) :
    genDerivFilter I t = 𝓝[<] 0 := by
  classical
  rw [genDerivFilter_def, ite_eq_left ht]

/-- At the maximum of a nontrivial interval `I`, `genDerivFilter I t` is `𝓝[>] 0`. -/
theorem genDerivFilter_of_isGreatest {I : Set ℝ} {t : ℝ} (hI : I.Nontrivial)
    (ht : IsGreatest I t) : genDerivFilter I t = 𝓝[>] 0 := by
  classical
  have hnot : ¬ IsLeast I t := by
    intro hleast
    obtain ⟨a, ha, b, hb, hab⟩ := hI
    have h1 : t ≤ a := hleast.2 ha
    have h2 : a ≤ t := ht.2 ha
    have h3 : t ≤ b := hleast.2 hb
    have h4 : b ≤ t := ht.2 hb
    exact hab (le_antisymm (h2.trans h3) (h4.trans h1))
  rw [genDerivFilter_def, ite_eq_right hnot, ite_eq_left ht]

/-- At an interior point of `I`, `genDerivFilter I t` is the punctured limit `𝓝[≠] 0`. -/
theorem genDerivFilter_of_not_boundary {I : Set ℝ} {t : ℝ} (hmin : ¬ IsLeast I t)
    (hmax : ¬ IsGreatest I t) : genDerivFilter I t = 𝓝[≠] 0 := by
  classical
  rw [genDerivFilter_def, ite_eq_right hmin, ite_eq_right hmax]

/-- `genDerivFilter I t` is always finer than the punctured filter `𝓝[≠] 0`. -/
theorem genDerivFilter_le_nhdsNE (I : Set ℝ) (t : ℝ) :
    genDerivFilter I t ≤ 𝓝[≠] 0 := by
  classical
  rw [genDerivFilter_def]
  split_ifs
  · exact nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx
  · exact nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx
  · exact le_rfl

/-- `genDerivFilter I t` is always `NeBot`. -/
theorem genDerivFilter_neBot (I : Set ℝ) (t : ℝ) : (genDerivFilter I t).NeBot := by
  classical
  rw [genDerivFilter_def]
  split_ifs <;> infer_instance

/-- `f : ℝ → ℝ` has generalized derivative `d` of order `α` at `t` within `I` with kernel `T`. -/
def HasGenDerivWithinAt (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (d : ℝ)
    (I : Set ℝ) (t : ℝ) : Prop :=
  Filter.Tendsto (genDiffQuot T α f t) (genDerivFilter I t) (𝓝 d)

/-- Definitional characterization of `HasGenDerivWithinAt`. -/
theorem hasGenDerivWithinAt_def {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {d : ℝ}
    {I : Set ℝ} {t : ℝ} :
    HasGenDerivWithinAt T α f d I t ↔
      Filter.Tendsto (genDiffQuot T α f t) (genDerivFilter I t) (𝓝 d) := by
  rfl

/-- Simp characterization of `HasGenDerivWithinAt`. -/
@[simp, grind =]
theorem hasGenDerivWithinAt_iff {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {d : ℝ}
    {I : Set ℝ} {t : ℝ} :
    HasGenDerivWithinAt T α f d I t ↔
      Filter.Tendsto (genDiffQuot T α f t) (genDerivFilter I t) (𝓝 d) := by
  rfl

/-- Uniqueness of the generalized derivative at `t` within `I`. -/
theorem HasGenDerivWithinAt.unique {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {d₁ d₂ : ℝ}
    {I : Set ℝ} {t : ℝ} (h₁ : HasGenDerivWithinAt T α f d₁ I t)
    (h₂ : HasGenDerivWithinAt T α f d₂ I t) : d₁ = d₂ := by
  have : (genDerivFilter I t).NeBot := genDerivFilter_neBot I t
  exact tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → ℝ` is `G_T^α`-differentiable at `t` within `I`. -/
def GenDifferentiableWithinAt (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) (t : ℝ) : Prop :=
  ∃ d : ℝ, HasGenDerivWithinAt T α f d I t

/-- Definitional characterization of `GenDifferentiableWithinAt`. -/
theorem genDifferentiableWithinAt_def {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} :
    GenDifferentiableWithinAt T α f I t ↔ ∃ d : ℝ, HasGenDerivWithinAt T α f d I t := by
  rfl

/-- Equational characterization of `GenDifferentiableWithinAt` for `grind`. -/
@[grind =]
theorem genDifferentiableWithinAt_iff {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} :
    GenDifferentiableWithinAt T α f I t ↔ ∃ d : ℝ, HasGenDerivWithinAt T α f d I t := by
  rfl

/-- Extract `GenDifferentiableWithinAt` from `HasGenDerivWithinAt`. -/
theorem HasGenDerivWithinAt.genDifferentiableWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ} (h : HasGenDerivWithinAt T α f d I t) :
    GenDifferentiableWithinAt T α f I t :=
  (genDifferentiableWithinAt_iff).mpr ⟨d, h⟩

/-- Totalized generalized derivative operator of order `α` at `t` within `I`, returning `0`
when `f` is not `G_T^α`-differentiable at `t` within `I`. -/
noncomputable def genDerivWithin (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ d : ℝ, HasGenDerivWithinAt T α f d I t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `genDerivWithin`. -/
theorem genDerivWithin_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (I : Set ℝ) (t : ℝ)
    [Decidable (GenDifferentiableWithinAt T α f I t)] :
    genDerivWithin T α f I t =
      if h : GenDifferentiableWithinAt T α f I t then
        Exists.choose ((genDifferentiableWithinAt_iff).mp h) else 0 := by
  classical
  unfold genDerivWithin
  refine dite_congr (propext genDifferentiableWithinAt_iff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- A `G_T^α`-differentiable function has `genDerivWithin T α f I t` as its derivative. -/
theorem GenDifferentiableWithinAt.hasGenDerivWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (h : GenDifferentiableWithinAt T α f I t) :
    HasGenDerivWithinAt T α f (genDerivWithin T α f I t) I t := by
  classical
  rw [genDerivWithin_def, dite_eq_left h]
  exact Exists.choose_spec ((genDifferentiableWithinAt_iff).mp h)

/-- Any generalized derivative `d` of `f` at `t` within `I` equals `genDerivWithin T α f I t`. -/
theorem HasGenDerivWithinAt.genDerivWithin {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {d : ℝ}
    {I : Set ℝ} {t : ℝ} (h : HasGenDerivWithinAt T α f d I t) :
    genDerivWithin T α f I t = d :=
  h.genDifferentiableWithinAt.hasGenDerivWithinAt.unique h

/-- Totalized fallback: `genDerivWithin T α f I t = 0` when not differentiable. -/
theorem genDerivWithin_zero_of_not_genDifferentiableWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (h : ¬ GenDifferentiableWithinAt T α f I t) :
    genDerivWithin T α f I t = 0 := by
  classical
  rw [genDerivWithin_def, dite_eq_right h]

end Defs

/-! ### 2. Interval Geometry and Congruence Along `genDerivFilter` -/

section Geometry

private lemma exists_lt_gt_of_not_boundary {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hmin : ¬ IsLeast I t) (hmax : ¬ IsGreatest I t) :
    (∃ u ∈ I, u < t) ∧ (∃ v ∈ I, t < v) := by
  constructor
  · by_contra! h
    exact hmin ⟨ht, fun y hy ↦ h y hy⟩
  · by_contra! h
    exact hmax ⟨ht, fun y hy ↦ h y hy⟩

private lemma nhdsWithin_sdiff_self_eq_of_isLeast {I : Set ℝ} {t : ℝ}
    (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hmin : IsLeast I t) :
    𝓝[I \ {t}] t = 𝓝[>] t := by
  have hgt : ∃ v ∈ I, t < v := by
    obtain ⟨a, ha, b, hb, hab⟩ := hInt
    rcases lt_or_ge t a with hta | hat
    · exact ⟨a, ha, hta⟩
    · have hat' : a = t := le_antisymm hat (hmin.2 ha)
      rcases lt_or_ge t b with htb | hbt
      · exact ⟨b, hb, htb⟩
      · have hbt' : b = t := le_antisymm hbt (hmin.2 hb)
        exact absurd (hat'.trans hbt'.symm) hab
  obtain ⟨v, hv, htv⟩ := hgt
  refine le_antisymm ?_ ?_
  · exact nhdsWithin_mono t fun x hx ↦ lt_of_le_of_ne (hmin.2 hx.1) (Ne.symm hx.2)
  · refine nhdsWithin_le_iff.mpr ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htv), self_mem_nhdsWithin] with x hxv htx
    have hxv' : x < v := hxv
    have htx' : t < x := htx
    exact ⟨hI.ordConnected.out ht hv ⟨htx'.le, hxv'.le⟩, ne_of_gt htx'⟩

private lemma nhdsWithin_sdiff_self_eq_of_isGreatest {I : Set ℝ} {t : ℝ}
    (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hmax : IsGreatest I t) :
    𝓝[I \ {t}] t = 𝓝[<] t := by
  have hlt : ∃ u ∈ I, u < t := by
    obtain ⟨a, ha, b, hb, hab⟩ := hInt
    rcases lt_or_ge a t with hat | hta
    · exact ⟨a, ha, hat⟩
    · have hat' : a = t := le_antisymm (hmax.2 ha) hta
      rcases lt_or_ge b t with hbt | htb
      · exact ⟨b, hb, hbt⟩
      · have hbt' : b = t := le_antisymm (hmax.2 hb) htb
        exact absurd (hat'.trans hbt'.symm) hab
  obtain ⟨u, hu, hut⟩ := hlt
  refine le_antisymm ?_ ?_
  · exact nhdsWithin_mono t fun x hx ↦ lt_of_le_of_ne (hmax.2 hx.1) hx.2
  · refine nhdsWithin_le_iff.mpr ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hut), self_mem_nhdsWithin] with x hux hxt
    have hux' : u < x := hux
    have hxt' : x < t := hxt
    exact ⟨hI.ordConnected.out hu ht ⟨hux'.le, hxt'.le⟩, ne_of_lt hxt'⟩

private lemma nhdsWithin_sdiff_self_eq_of_interior {I : Set ℝ} {t : ℝ}
    (hI : Convex ℝ I) (ht : t ∈ I) (hmin : ¬ IsLeast I t) (hmax : ¬ IsGreatest I t) :
    𝓝[I \ {t}] t = 𝓝[≠] t := by
  obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, htv⟩⟩ := exists_lt_gt_of_not_boundary ht hmin hmax
  refine le_antisymm (nhdsWithin_mono t fun _ hx ↦ hx.2) (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hut htv), self_mem_nhdsWithin] with x hxu hne
  exact ⟨hI.ordConnected.out hu hv ⟨hxu.1.le, hxu.2.le⟩, hne⟩

/-- On any nontrivial convex interval `I` with `t ∈ I` and `0 < c`, every point `t - k * h * c`
for `k ≤ n` eventually lies in `I` along `genDerivFilter I t`. -/
theorem eventually_sub_mul_mem_of_genDerivFilter {I : Set ℝ} {t c : ℝ} (n : ℕ)
    (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hc : 0 < c) :
    ∀ᶠ h in genDerivFilter I t, ∀ k ≤ n, t - (k : ℝ) * h * c ∈ I := by
  have hm : (0 : ℝ) < ((max n 1 : ℕ) : ℝ) * c := by positivity
  by_cases hmin : IsLeast I t
  · rw [genDerivFilter_of_isLeast hmin]
    have hmem : ∀ᶠ x in 𝓝[I \ {t}] t, x ∈ I :=
      eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.1
    rw [nhdsWithin_sdiff_self_eq_of_isLeast hI hInt ht hmin] at hmem
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    have hleft : Ioi (-(δ / (((max n 1 : ℕ) : ℝ) * c))) ∈ 𝓝 (0 : ℝ) :=
      Ioi_mem_nhds (neg_lt_zero.mpr (div_pos hδ hm))
    filter_upwards [nhdsWithin_le_nhds hleft, self_mem_nhdsWithin] with h hh hlt k hk
    have hlt' : h < 0 := hlt
    have hh' : -(δ / (((max n 1 : ℕ) : ℝ) * c)) < h := hh
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using ht
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hkm : (k : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast hk.trans (le_max_left n 1)
      have hkhc : (k : ℝ) * h * c < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hkpos hlt') hc
      have hdiff_pos : t < t - (k : ℝ) * h * c := by linarith
      have hdist : t - (k : ℝ) * h * c - t < δ := by
        have hnh : -h < δ / (((max n 1 : ℕ) : ℝ) * c) := by linarith
        have h1 : (k : ℝ) * (-h) * c ≤ ((max n 1 : ℕ) : ℝ) * (-h) * c := by
          gcongr; linarith
        have h2 : ((max n 1 : ℕ) : ℝ) * (-h) * c < δ := by
          calc ((max n 1 : ℕ) : ℝ) * (-h) * c
              = (((max n 1 : ℕ) : ℝ) * c) * (-h) := by ring
            _ < (((max n 1 : ℕ) : ℝ) * c) * (δ / (((max n 1 : ℕ) : ℝ) * c)) := by gcongr
            _ = δ := mul_div_cancel₀ δ hm.ne'
        linarith
      refine hsub ⟨?_, hdiff_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hdiff_pos)]
      exact hdist
  · by_cases hmax : IsGreatest I t
    · rw [genDerivFilter_of_isGreatest hInt hmax]
      have hmem : ∀ᶠ x in 𝓝[I \ {t}] t, x ∈ I :=
        eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.1
      rw [nhdsWithin_sdiff_self_eq_of_isGreatest hI hInt ht hmax] at hmem
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
      have hright : Iio (δ / (((max n 1 : ℕ) : ℝ) * c)) ∈ 𝓝 (0 : ℝ) :=
        Iio_mem_nhds (div_pos hδ hm)
      filter_upwards [nhdsWithin_le_nhds hright, self_mem_nhdsWithin] with h hh hgt k hk
      have hgt' : 0 < h := hgt
      have hh' : h < δ / (((max n 1 : ℕ) : ℝ) * c) := hh
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using ht
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hkm : (k : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast hk.trans (le_max_left n 1)
        have hkhc : 0 < (k : ℝ) * h * c := mul_pos (mul_pos hkpos hgt') hc
        have hdiff_lt : t - (k : ℝ) * h * c < t := by linarith
        have hdist : t - (t - (k : ℝ) * h * c) < δ := by
          have h1 : (k : ℝ) * h * c ≤ ((max n 1 : ℕ) : ℝ) * h * c := by gcongr
          have h2 : ((max n 1 : ℕ) : ℝ) * h * c < δ := by
            calc ((max n 1 : ℕ) : ℝ) * h * c
                = (((max n 1 : ℕ) : ℝ) * c) * h := by ring
              _ < (((max n 1 : ℕ) : ℝ) * c) * (δ / (((max n 1 : ℕ) : ℝ) * c)) := by gcongr
              _ = δ := mul_div_cancel₀ δ hm.ne'
          linarith
        refine hsub ⟨?_, hdiff_lt⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hdiff_lt)]
        linarith
    · rw [genDerivFilter_of_not_boundary hmin hmax]
      obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, htv⟩⟩ := exists_lt_gt_of_not_boundary ht hmin hmax
      set δ := min (t - u) (v - t)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hut) (sub_pos.mpr htv)
      have hsub_ball : Metric.ball t δ ⊆ I := fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
        have hux : u ≤ x := by linarith [min_le_left (t - u) (v - t)]
        have hxv : x ≤ v := by linarith [min_le_right (t - u) (v - t)]
        exact hI.ordConnected.out hu hv ⟨hux, hxv⟩
      have hball : Metric.ball (0 : ℝ) (δ / (((max n 1 : ℕ) : ℝ) * c)) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (div_pos hδ hm)
      filter_upwards [nhdsWithin_le_nhds hball] with h hh k hk
      apply hsub_ball
      rw [Metric.mem_ball, Real.dist_eq] at hh ⊢
      have hkm : (k : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast hk.trans (le_max_left n 1)
      have habs : |t - (k : ℝ) * h * c - t| = (k : ℝ) * |h| * c := by
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
          abs_of_pos hc]
      rw [habs]
      calc (k : ℝ) * |h| * c ≤ ((max n 1 : ℕ) : ℝ) * |h| * c := by gcongr
        _ = (((max n 1 : ℕ) : ℝ) * c) * |h - 0| := by simp only [sub_zero]; ring
        _ < (((max n 1 : ℕ) : ℝ) * c) * (δ / (((max n 1 : ℕ) : ℝ) * c)) := by gcongr
        _ = δ := mul_div_cancel₀ δ hm.ne'

/-- Under `HasGenDerivWithinAt` on a nontrivial interval `I`, agreeing with another function on
`I` preserves the generalized derivative. -/
theorem HasGenDerivWithinAt.congr_of_eqOn {T : ℝ → ℝ → ℝ} {α : ℝ} {f₁ f₂ : ℝ → ℝ} {d : ℝ}
    {I : Set ℝ} {t : ℝ} (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T t α) (heq : Set.EqOn f₁ f₂ I) (h : HasGenDerivWithinAt T α f₁ d I t) :
    HasGenDerivWithinAt T α f₂ d I t := by
  rw [hasGenDerivWithinAt_iff] at h ⊢
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_sub_mul_mem_of_genDerivFilter ⌈α⌉₊ hI hInt ht hT] with h hh
  simp only [genDiffQuot_apply]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ ⌈α⌉₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [heq (hh k hk')]

/-- Mapping `h ↦ t - h * c` carries `genDerivFilter I t` to `𝓝[I \ {t}] t`. -/
theorem tendsto_sub_mul_nhdsWithin {I : Set ℝ} {t c : ℝ}
    (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hc : 0 < c) :
    Tendsto (fun h : ℝ ↦ t - h * c) (genDerivFilter I t) (𝓝[I \ {t}] t) := by
  have hcont : ContinuousAt (fun h : ℝ ↦ t - h * c) 0 := by fun_prop
  have hlim : Tendsto (fun h : ℝ ↦ t - h * c) (genDerivFilter I t) (𝓝 t) := by
    have := hcont.tendsto.mono_left (genDerivFilter_le_nhdsNE I t |>.trans nhdsWithin_le_nhds)
    simpa using this
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
  filter_upwards [eventually_sub_mul_mem_of_genDerivFilter 1 hI hInt ht hc,
    genDerivFilter_le_nhdsNE I t self_mem_nhdsWithin] with h hmem hne
  have hne' : h ≠ 0 := hne
  refine ⟨by simpa using hmem 1 le_rfl, ?_⟩
  simp only [mem_singleton_iff]
  intro heq
  have hmul : h * c = 0 := by linarith
  exact (mul_eq_zero.mp hmul).elim hne' hc.ne'

/-- Mapping `x ↦ (t - x) / c` carries `𝓝[I \ {t}] t` back to `genDerivFilter I t`. -/
theorem tendsto_sub_div_genDerivFilter {I : Set ℝ} {t c : ℝ}
    (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (t - x) / c) (𝓝[I \ {t}] t) (genDerivFilter I t) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (t - x) / c) t := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ (t - x) / c) (𝓝[I \ {t}] t) (𝓝 0) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := I \ {t}))
    simpa using this
  by_cases hmin : IsLeast I t
  · rw [genDerivFilter_of_isLeast hmin, nhdsWithin_sdiff_self_eq_of_isLeast hI hInt ht hmin]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))
      simpa using this) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_neg_of_neg_of_pos (sub_neg.mpr hx) hc
  · by_cases hmax : IsGreatest I t
    · rw [genDerivFilter_of_isGreatest hInt hmax,
        nhdsWithin_sdiff_self_eq_of_isGreatest hI hInt ht hmax]
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
        simpa using this) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_pos (sub_pos.mpr hx) hc
    · rw [genDerivFilter_of_not_boundary hmin hmax]
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hx.2)) hc.ne'

end Geometry

/-! ### 3. Order `(0, 1]` Equivalence and Conformable Bridge (`t:comp` (2)) -/

section OrderOneBridge

/-- Pointwise equivalence between `HasGenDerivWithinAt` and `HasDerivWithinAt` for `α ∈ (0, 1]`
on a nontrivial interval `I`, including at left/right endpoints (`t:comp` (2)). -/
theorem hasGenDerivWithinAt_iff_hasDerivWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {d : ℝ}
    {I : Set ℝ} {t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T t α) :
    HasGenDerivWithinAt T α f d I t ↔ HasDerivWithinAt f (d / T t α) I t := by
  have hceil : ⌈α⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hα1)) (Nat.ceil_pos.mpr hα0)
  have hquot_eq : ∀ h : ℝ, h ≠ 0 →
      genDiffQuot T α f t h = T t α * slope f t (t - h * T t α) := by
    intro h hh
    rw [genDiffQuot_apply, hceil]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, zero_mul, sub_zero, Nat.choose_self,
      CharP.cast_eq_zero, one_mul, pow_succ, neg_mul]
    rw [slope_def_field]
    have htne : t - h * T t α ≠ t := by
      intro heq
      have hmul : h * T t α = 0 := by linarith
      exact (mul_eq_zero.mp hmul).elim hh hT.ne'
    have hsub : t - h * T t α - t = -(h * T t α) := by ring
    rw [hsub]
    field_simp [hT.ne', hh]
    ring
  rw [hasGenDerivWithinAt_iff, hasDerivWithinAt_iff_tendsto_slope]
  constructor
  · intro hgen
    have hlim : Tendsto (fun x ↦ T t α * slope f t x) (𝓝[I \ {t}] t) (𝓝 d) := by
      have hcomp := hgen.comp (tendsto_sub_div_genDerivFilter hI hInt ht hT)
      refine Tendsto.congr' ?_ hcomp
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : (t - x) / T t α ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hx.2)) hT.ne'
      rw [Function.comp_apply, hquot_eq ((t - x) / T t α) hne]
      congr 1
      have : t - (t - x) / T t α * T t α = x := by
        rw [div_mul_cancel₀ _ hT.ne']
        ring
      rw [this]
    have hdiv := hlim.const_mul (T t α)⁻¹
    simp only [inv_mul_cancel_left₀ hT.ne', ← div_eq_inv_mul] at hdiv
    exact hdiv
  · intro hslope
    have hmul := hslope.const_mul (T t α)
    rw [mul_div_cancel₀ _ hT.ne'] at hmul
    have hcomp := hmul.comp (tendsto_sub_mul_nhdsWithin hI hInt ht hT)
    refine Tendsto.congr' ?_ hcomp
    filter_upwards [genDerivFilter_le_nhdsNE I t self_mem_nhdsWithin] with h hh
    exact (hquot_eq h hh).symm

/-- Equivalence of `GenDifferentiableWithinAt` and `DifferentiableWithinAt` for `α ∈ (0, 1]`
on a nontrivial interval `I` (`t:comp` (2)). -/
theorem genDifferentiableWithinAt_iff_differentiableWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T t α) :
    GenDifferentiableWithinAt T α f I t ↔ DifferentiableWithinAt ℝ f I t := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := (genDifferentiableWithinAt_iff).mp h
    exact ((hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT).mp
      hd).differentiableWithinAt
  · intro hf
    exact (genDifferentiableWithinAt_iff).mpr ⟨T t α * derivWithin f I t,
      (hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT).mpr
        (by rw [mul_div_cancel_left₀ _ hT.ne']; exact hf.hasDerivWithinAt)⟩

/-- Derivative value formula `G_T^α f(t) = T(t, α) * derivWithin f I t` for `α ∈ (0, 1]`
(`t:comp` (2)). -/
theorem genDerivWithin_eq_mul_derivWithin {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T t α) :
    genDerivWithin T α f I t = T t α * derivWithin f I t := by
  by_cases hf : DifferentiableWithinAt ℝ f I t
  · have hgen : HasGenDerivWithinAt T α f (T t α * derivWithin f I t) I t :=
      (hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT).mpr
        (by rw [mul_div_cancel_left₀ _ hT.ne']; exact hf.hasDerivWithinAt)
    exact hgen.genDerivWithin
  · have hnot : ¬ GenDifferentiableWithinAt T α f I t := by
      rwa [genDifferentiableWithinAt_iff_differentiableWithinAt hα0 hα1 hI hInt ht hT]
    rw [genDerivWithin_zero_of_not_genDifferentiableWithinAt hnot,
      derivWithin_zero_of_not_differentiableWithinAt hf, mul_zero]

/-- On `(0, ∞)` with the Khalil kernel `T t α = t ^ (1 - α)` and `α ∈ (0, 1]`,
`HasGenDerivWithinAt` matches `HasConformableDerivAt`. -/
theorem hasGenDerivWithinAt_conformable_iff {α : ℝ} {f : ℝ → ℝ} {d t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    HasGenDerivWithinAt (fun s a ↦ s ^ (1 - a)) α f d (Ioi 0) t ↔
      HasConformableDerivAt α f d t := by
  have hT : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos ht _
  have hI : Convex ℝ (Ioi (0 : ℝ)) := convex_Ioi 0
  have hInt : (Ioi (0 : ℝ)).Nontrivial := ⟨1, by simp, 2, by simp, by norm_num⟩
  have hwithin : HasDerivWithinAt f (d / t ^ (1 - α)) (Ioi 0) t ↔
      HasDerivAt f (d / t ^ (1 - α)) t :=
    ⟨fun h ↦ h.hasDerivAt (isOpen_Ioi.mem_nhds ht), fun h ↦ h.hasDerivWithinAt⟩
  rw [hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT, hwithin,
    hasConformableDerivAt_iff_hasDerivAt ht, smul_eq_mul]
  have hinv : t ^ (α - 1) * d = d / t ^ (1 - α) := by
    have h1 : t ^ (α - 1) = (t ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg ht.le]
      congr 1; ring
    rw [h1, inv_mul_eq_div]
  rw [hinv]

/-- On `(0, ∞)` with the Khalil kernel `T t α = t ^ (1 - α)` and `α ∈ (0, 1]`,
`genDerivWithin` equals `conformableDeriv`. -/
theorem genDerivWithin_conformable_eq {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    genDerivWithin (fun s a ↦ s ^ (1 - a)) α f (Ioi 0) t = conformableDeriv α f t := by
  have hT : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos ht _
  have hI : Convex ℝ (Ioi (0 : ℝ)) := convex_Ioi 0
  have hInt : (Ioi (0 : ℝ)).Nontrivial := ⟨1, by simp, 2, by simp, by norm_num⟩
  rw [genDerivWithin_eq_mul_derivWithin hα0 hα1 hI hInt ht hT,
    conformableDeriv_eq_mul_deriv α f ht,
    derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)]

end OrderOneBridge

/-! ### 4. Higher-Order Peano Taylor Theorem and Arbitrary-Order Bridge (`t:comp` (1)) -/

section ArbitraryOrderBridge

/-- Pointwise `n`-th order differentiability of `f` at `t` within `I`: `n = 0` holds trivially,
`n = 1` is `DifferentiableWithinAt ℝ f I t`, and `n + 2` requires `f` to be differentiable within
`I` on a neighborhood of `t` in `I` with `(n + 1)`-th order differentiability of `derivWithin f I`
at `t`. -/
def HigherDifferentiableWithinAt : ℕ → (ℝ → ℝ) → Set ℝ → ℝ → Prop
  | 0, _, _, _ => True
  | 1, f, I, t => DifferentiableWithinAt ℝ f I t
  | n + 2, f, I, t =>
      (∀ᶠ y in 𝓝[I] t, DifferentiableWithinAt ℝ f I y) ∧
        HigherDifferentiableWithinAt (n + 1) (derivWithin f I) I t

/-- `f` has `n`-th order derivative `d` at `t` within `I`. -/
def HasHigherDerivWithinAt (n : ℕ) (f : ℝ → ℝ) (d : ℝ) (I : Set ℝ) (t : ℝ) : Prop :=
  HigherDifferentiableWithinAt n f I t ∧ iteratedDerivWithin n f I t = d

/-- Characterization of `HasHigherDerivWithinAt` at order `0`. -/
@[simp]
theorem hasHigherDerivWithinAt_zero_iff {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ} :
    HasHigherDerivWithinAt 0 f d I t ↔ f t = d := by
  simp [HasHigherDerivWithinAt, HigherDifferentiableWithinAt]

/-- Characterization of `HasHigherDerivWithinAt` at order `1`. -/
theorem hasHigherDerivWithinAt_one_iff {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ}
    (ht : UniqueDiffWithinAt ℝ I t) :
    HasHigherDerivWithinAt 1 f d I t ↔ HasDerivWithinAt f d I t := by
  simp only [HasHigherDerivWithinAt, HigherDifferentiableWithinAt, iteratedDerivWithin_one]
  constructor
  · rintro ⟨hf, hd⟩
    rw [← hd]
    exact hf.hasDerivWithinAt
  · intro h
    exact ⟨h.differentiableWithinAt, h.derivWithin ht⟩

/-- Smoothness (`ContDiffWithinAt ℝ n f I t` for `n : ℕ`) implies `HigherDifferentiableWithinAt`. -/
theorem higherDifferentiableWithinAt_of_contDiffWithinAt :
    ∀ {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ},
      UniqueDiffOn ℝ I → t ∈ I → ContDiffWithinAt ℝ n f I t →
      HigherDifferentiableWithinAt n f I t
  | 0, _, _, _, _, _, _ => trivial
  | 1, f, I, t, _, _, hf => hf.differentiableWithinAt one_ne_zero
  | n + 2, f, I, t, hIu, ht, hf => by
      have hne : ((n + 2 : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by
        intro h
        exact ENat.natCast_ne_top (n + 2) (WithTop.coe_inj.mp h)
      have hsub : ∀ᶠ y in 𝓝[I] t, ContDiffWithinAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f I y := by
        simpa [insert_eq_of_mem ht] using hf.eventually hne
      refine ⟨?_, ?_⟩
      · filter_upwards [hsub] with y hy
        exact hy.differentiableWithinAt (by norm_cast)
      · refine higherDifferentiableWithinAt_of_contDiffWithinAt hIu ht ?_
        have hmn : ((n + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by norm_cast
        exact hf.derivWithin hIu hmn ht

/-- Finite-difference forward operator `Δ f x = f x - f (x - 1)`. -/
private def fwdDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (x - 1)

private lemma fwdDiff_iterate_eq (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (fwdDiff^[n] f) x =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * f (x - k) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (fwdDiff f) x]
    simp only [fwdDiff, mul_sub, Finset.sum_sub_distrib]
    have hsplit1 :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * f (x - k) =
        f x + ∑ k ∈ Finset.Ico 1 (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * f (x - k) := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos n), Finset.sum_range_one]
      simp
    have hsplit2 :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * f (x - k - 1) =
        (∑ k ∈ Finset.Ico 1 (n + 1),
          (-1 : ℝ) ^ (k - 1) * ((Nat.choose n (k - 1) : ℕ) : ℝ) * f (x - k)) +
        (-1 : ℝ) ^ n * ((Nat.choose n n : ℕ) : ℝ) * f (x - ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hshift :
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * f (x - k - 1) =
          ∑ k ∈ Finset.Ico 1 (n + 1),
            (-1 : ℝ) ^ (k - 1) * ((Nat.choose n (k - 1) : ℕ) : ℝ) * f (x - k) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_tsub_cancel_left]
        have hkarg : x - (k : ℝ) - 1 = x - ((1 + k : ℕ) : ℝ) := by push_cast; ring
        rw [hkarg]
      rw [hshift]
      have hnarg : x - (n : ℝ) - 1 = x - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hnarg]
    have htarget :
        ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * ((Nat.choose (n + 1) k : ℕ) : ℝ) * f (x - k) =
        f x + (∑ k ∈ Finset.Ico 1 (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose (n + 1) k : ℕ) : ℝ) * f (x - k)) +
        (-1 : ℝ) ^ (n + 1) * ((Nat.choose (n + 1) (n + 1) : ℕ) : ℝ) *
          f (x - ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos n),
        Finset.sum_range_one]
      simp
    rw [hsplit1, hsplit2, htarget]
    have hmid :
        (∑ k ∈ Finset.Ico 1 (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * f (x - k)) -
        (∑ k ∈ Finset.Ico 1 (n + 1),
          (-1 : ℝ) ^ (k - 1) * ((Nat.choose n (k - 1) : ℕ) : ℝ) * f (x - k)) =
        ∑ k ∈ Finset.Ico 1 (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose (n + 1) k : ℕ) : ℝ) * f (x - k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Ico.mp hk).1)
      simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    have hlast :
        (-1 : ℝ) ^ n * ((Nat.choose n n : ℕ) : ℝ) * f (x - ((n + 1 : ℕ) : ℝ)) =
        -((-1 : ℝ) ^ (n + 1) * ((Nat.choose (n + 1) (n + 1) : ℕ) : ℝ) *
          f (x - ((n + 1 : ℕ) : ℝ))) := by
      simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
      ring
    linarith

private lemma fwdDiff_iterate_linear {n : ℕ} (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    (fwdDiff^[n] (fun y ↦ a * f y + b * g y)) x =
      a * (fwdDiff^[n] f) x + b * (fwdDiff^[n] g) x := by
  simp only [fwdDiff_iterate_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma fwdDiff_iterate_sum {n : ℕ} {s : Finset ℕ} (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x : ℝ) :
    (fwdDiff^[n] (fun y ↦ ∑ i ∈ s, c i * f i y)) x =
      ∑ i ∈ s, c i * (fwdDiff^[n] (f i)) x := by
  induction s using Finset.induction with
  | empty => simp [fwdDiff_iterate_eq]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : (fun y ↦ c i * f i y + ∑ x ∈ s, c x * f x y) =
        (fun y ↦ c i * f i y + 1 * (∑ x ∈ s, c x * f x y)) := by
      ext y; ring
    rw [h1, fwdDiff_iterate_linear, one_mul, ih]

private lemma fwdDiff_iterate_pow_eq (n j : ℕ) (hjn : j ≤ n) (x : ℝ) :
    (fwdDiff^[n] (fun y : ℝ ↦ y ^ j)) x = if j = n then (Nat.factorial n : ℝ) else 0 := by
  induction n generalizing j x with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjn
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases j with _ | j
    · simp [fwdDiff, fwdDiff_iterate_eq]
    · have hj_le : j ≤ n := Nat.succ_le_succ_iff.mp hjn
      have hdiff : fwdDiff (fun y : ℝ ↦ y ^ (j + 1)) =
          fun y : ℝ ↦ ∑ r ∈ Finset.range (j + 1),
            (-(((Nat.choose (j + 1) r : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1 - r))) * y ^ r := by
        ext y
        simp only [fwdDiff]
        have hbin := sub_pow y (1 : ℝ) (j + 1)
        simp only [one_pow, mul_one] at hbin
        rw [hbin, Finset.sum_range_succ]
        have hlast : (-1 : ℝ) ^ (j + 1 + (j + 1)) * y ^ (j + 1) *
            ((Nat.choose (j + 1) (j + 1) : ℕ) : ℝ) = y ^ (j + 1) := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, Nat.choose_self,
            Nat.cast_one, mul_one]
        rw [hlast, sub_add_eq_sub_sub_swap, sub_self, zero_sub, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrlt : r < j + 1 := Finset.mem_range.mp hr
        have hparity : (-1 : ℝ) ^ (r + (j + 1)) = (-1 : ℝ) ^ (j + 1 - r) := by
          have hsum_eq : r + (j + 1) = (j + 1 - r) + 2 * r := by omega
          rw [hsum_eq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        rw [hparity]
        ring
      rw [hdiff, fwdDiff_iterate_sum]
      have hih : ∀ r ∈ Finset.range (j + 1),
          (fwdDiff^[n] (fun y : ℝ ↦ y ^ r)) x =
            if r = n then (Nat.factorial n : ℝ) else 0 :=
        fun r hr ↦ ih r (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hj_le) x
      have hsum :
          ∑ r ∈ Finset.range (j + 1),
            (-(((Nat.choose (j + 1) r : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1 - r))) *
              (fwdDiff^[n] (fun y : ℝ ↦ y ^ r)) x =
          if j + 1 = n + 1 then (Nat.factorial (n + 1) : ℝ) else 0 := by
        by_cases hjn' : j = n
        · rw [hjn', Finset.sum_eq_single n]
          · rw [hih n (by rw [hjn']; exact Finset.mem_range.mpr (Nat.lt_succ_self n))]
            simp [Nat.factorial_succ]
          · intro r hr hrn
            rw [hih r (by rw [hjn']; exact hr), ite_eq_right_iff.mpr (fun h ↦ absurd h hrn),
              mul_zero]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
        · have hjlt : j < n := lt_of_le_of_ne hj_le hjn'
          have hne : j + 1 ≠ n + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrlt : r < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hjlt
          rw [hih r hr, ite_eq_right_iff.mpr (fun h ↦ absurd h hrlt.ne), mul_zero]
      exact hsum

private lemma finite_diff_pow_identity (n j : ℕ) (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * (-(k : ℝ)) ^ j =
    if j = n then (Nat.factorial n : ℝ) else 0 := by
  have h := fwdDiff_iterate_pow_eq n j hjn 0
  rw [fwdDiff_iterate_eq] at h
  simpa using h

/-- Peano form of Taylor's theorem for `HigherDifferentiableWithinAt n f I t` (`1 ≤ n`). -/
private theorem peano_taylor_remainder (n : ℕ) :
    ∀ {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ},
      1 ≤ n → Convex ℝ I → t ∈ I → HigherDifferentiableWithinAt n f I t →
      ∀ ε > 0, ∀ᶠ x in 𝓝[I] t,
        |f x - ∑ k ∈ Finset.range (n + 1),
          (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f I t * (x - t) ^ k| ≤
            ε * |x - t| ^ n := by
  induction n with
  | zero => intro f I t hn; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro f I t _ _ _ hf ε hε
      have hd : HasDerivWithinAt f (derivWithin f I t) I t := hf.hasDerivWithinAt
      have ho := hasDerivWithinAt_iff_isLittleO.mp hd
      have hbound := ho.bound hε
      filter_upwards [hbound] with x hx
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDerivWithin_zero, pow_zero, mul_one,
        Nat.factorial_one, iteratedDerivWithin_one, pow_one, smul_eq_mul,
        Real.norm_eq_abs] at hx ⊢
      convert hx using 2
      ring
    | succ n =>
      intro f I t _ hI ht ⟨hnear, hrec⟩ ε hε
      have ih' := ih (Nat.succ_pos n) hI ht hrec ε hε
      let g := derivWithin f I
      let R : ℝ → ℝ := fun x ↦
        f x - ∑ k ∈ Finset.range (n + 3),
          (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f I t * (x - t) ^ k
      let R' : ℝ → ℝ := fun y ↦
        g y - ∑ k ∈ Finset.range (n + 2),
          (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k g I t * (y - t) ^ k
      have hnear_ball : ∀ᶠ y in 𝓝[I] t,
          DifferentiableWithinAt ℝ f I y ∧ |R' y| ≤ ε * |y - t| ^ (n + 1) :=
        hnear.and ih'
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnear_ball
      refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
      have hxI : x ∈ I := hx.2
      have hxt : |x - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx.1
      let S : Set ℝ := I ∩ Metric.closedBall t |x - t|
      have hS_conv : Convex ℝ S := hI.inter (convex_closedBall t |x - t|)
      have htS : t ∈ S := ⟨ht, by simp⟩
      have hxS : x ∈ S := ⟨hxI, by simp [Metric.mem_closedBall, Real.dist_eq]⟩
      have hS_deriv : ∀ y ∈ S, HasDerivWithinAt R (R' y) S y := by
        intro y hy
        have hy_ball : y ∈ Metric.ball t δ ∩ I := by
          refine ⟨?_, hy.1⟩
          rw [Metric.mem_ball, Real.dist_eq]
          have hy_cb : |y - t| ≤ |x - t| := by
            simpa [Metric.mem_closedBall, Real.dist_eq] using hy.2
          exact hy_cb.trans_lt hxt
        have hf_diff : HasDerivWithinAt f (g y) I y := (hδ_sub hy_ball).1.hasDerivWithinAt
        have hf_diffS : HasDerivWithinAt f (g y) S y := hf_diff.mono Set.inter_subset_left
        have hpoly : HasDerivWithinAt
            (fun z ↦ ∑ k ∈ Finset.range (n + 3),
              (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f I t * (z - t) ^ k)
            (∑ k ∈ Finset.range (n + 2),
              (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k g I t * (y - t) ^ k) S y := by
          have hterm : ∀ k ∈ Finset.range (n + 3),
              HasDerivWithinAt
                (fun z ↦ (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f I t * (z - t) ^ k)
                ((Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f I t *
                  ((k : ℝ) * (y - t) ^ (k - 1) * 1)) S y := by
            intro k _
            exact (((hasDerivWithinAt_id y S).sub_const t).pow k).const_mul _
          have hsum := HasDerivWithinAt.fun_sum hterm
          refine hsum.congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsucc : iteratedDerivWithin (k + 1) f I t = iteratedDerivWithin k g I t := by
            rw [iteratedDerivWithin_succ']
          rw [hsucc, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hk1]
        exact hf_diffS.sub hpoly
      have hS_bound : ∀ y ∈ S, ‖R' y‖ ≤ ε * |x - t| ^ (n + 1) := by
        intro y hy
        have hy_ball : y ∈ Metric.ball t δ ∩ I := by
          refine ⟨?_, hy.1⟩
          rw [Metric.mem_ball, Real.dist_eq]
          have hy_cb : |y - t| ≤ |x - t| := by
            simpa [Metric.mem_closedBall, Real.dist_eq] using hy.2
          exact hy_cb.trans_lt hxt
        have h1 : |R' y| ≤ ε * |y - t| ^ (n + 1) := (hδ_sub hy_ball).2
        have hy_cb : |y - t| ≤ |x - t| := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hy.2
        have hpow : |y - t| ^ (n + 1) ≤ |x - t| ^ (n + 1) := by gcongr
        rw [Real.norm_eq_abs]
        exact h1.trans (mul_le_mul_of_nonneg_left hpow hε.le)
      have hmvt := hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hS_deriv hS_bound htS hxS
      have hRt : R t = 0 := by
        simp only [R]
        rw [Finset.sum_range_succ']
        simp [sub_self]
      rw [hRt, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      calc |R x| ≤ ε * |x - t| ^ (n + 1) * |x - t| := hmvt
        _ = ε * |x - t| ^ (n + 2) := by rw [pow_succ]; ring

private lemma tendsto_finset_sum_zero {α : Type*} {F : Filter α} (s : Finset ℕ)
    {g : ℕ → α → ℝ} (hg : ∀ k ∈ s, Tendsto (g k) F (𝓝 0)) :
    Tendsto (fun x ↦ ∑ k ∈ s, g k x) F (𝓝 0) := by
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have h1 := hg k (Finset.mem_insert_self k s)
    have h2 := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simpa using h1.add h2

/-- Comparison theorem between `G_T^α` and the ordinary `⌈α⌉₊`-th derivative (`t:comp` (1)):
if `D^{⌈α⌉} f` exists at `t ∈ I`, then `f` is `G_T^α`-differentiable at `t` with
`G_T^α f(t) = T(t, α)^⌈α⌉ * D^{⌈α⌉} f(t)`. -/
theorem hasGenDerivWithinAt_of_hasHigherDerivWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ}
    {d : ℝ} {I : Set ℝ} {t : ℝ} (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial)
    (ht : t ∈ I) (hT : 0 < T t α) (hf : HasHigherDerivWithinAt ⌈α⌉₊ f d I t) :
    HasGenDerivWithinAt T α f (T t α ^ ⌈α⌉₊ * d) I t := by
  set n := ⌈α⌉₊
  have hn_pos : 1 ≤ n := Nat.ceil_pos.mpr hα
  let P : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range (n + 1),
      (Nat.factorial j : ℝ)⁻¹ * iteratedDerivWithin j f I t * (x - t) ^ j
  let R : ℝ → ℝ := fun x ↦ f x - P x
  have hPeano := peano_taylor_remainder n hn_pos hI ht hf.1
  have hpoly_quot : ∀ h ≠ 0,
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * P (t - (k : ℝ) * h * T t α)) / h ^ n =
      T t α ^ n * d := by
    intro h hh
    have hP_eval : ∀ k : ℕ,
        P (t - (k : ℝ) * h * T t α) =
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.factorial j : ℝ)⁻¹ * iteratedDerivWithin j f I t * (h * T t α) ^ j) *
            (-(k : ℝ)) ^ j := by
      intro k
      simp only [P, sub_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : -((k : ℝ) * h * T t α) = (-(k : ℝ)) * (h * T t α) := by ring
      rw [this, mul_pow]
      ring
    simp_rw [hP_eval]
    have hswap :
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) *
          (∑ j ∈ Finset.range (n + 1),
            ((Nat.factorial j : ℝ)⁻¹ * iteratedDerivWithin j f I t * (h * T t α) ^ j) *
              (-(k : ℝ)) ^ j) =
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.factorial j : ℝ)⁻¹ * iteratedDerivWithin j f I t * (h * T t α) ^ j) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * (-(k : ℝ)) ^ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    have hsum_j :
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.factorial j : ℝ)⁻¹ * iteratedDerivWithin j f I t * (h * T t α) ^ j) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * (-(k : ℝ)) ^ j =
        iteratedDerivWithin n f I t * (h * T t α) ^ n := by
      rw [Finset.sum_eq_single n]
      · rw [finite_diff_pow_identity n n le_rfl, ite_eq_left rfl]
        have hnfact : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hnfact]
      · intro j hj hjn
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [finite_diff_pow_identity n j hjle]
        simp [hjn]
      · intro hnmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnmem
    rw [hsum_j, hf.2, mul_pow]
    field_simp [pow_ne_zero n hh]
  have hR_term : ∀ k ≤ n,
      Tendsto (fun h : ℝ ↦ R (t - (k : ℝ) * h * T t α) / h ^ n) (genDerivFilter I t) (𝓝 0) := by
    intro k hk
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hPeano' := hPeano (ε / (2 * ((n : ℝ) * T t α + 1) ^ n)) (by positivity)
    obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp hPeano'
    have hball : ∀ᶠ h in genDerivFilter I t, |h| < δ / ((n : ℝ) * T t α + 1) := by
      have hm_lim : Tendsto (fun h : ℝ ↦ |h|) (genDerivFilter I t) (𝓝 0) :=
        (continuous_abs.tendsto 0 |>.mono_left
          (genDerivFilter_le_nhdsNE I t |>.trans nhdsWithin_le_nhds)).trans (by simp)
      exact hm_lim (Iio_mem_nhds (by positivity))
    filter_upwards [eventually_sub_mul_mem_of_genDerivFilter n hI hInt ht hT,
      genDerivFilter_le_nhdsNE I t self_mem_nhdsWithin, hball] with h hmemI hne hh_lt
    have hkmem : t - (k : ℝ) * h * T t α ∈ I := hmemI k hk
    have hdist : dist (t - (k : ℝ) * h * T t α) t < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hT]
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
      calc (k : ℝ) * |h| * T t α ≤ (n : ℝ) * |h| * T t α := by gcongr
        _ < ((n : ℝ) * T t α + 1) * (δ / ((n : ℝ) * T t α + 1)) := by
          have hadd : (n : ℝ) * |h| * T t α ≤ ((n : ℝ) * T t α + 1) * |h| := by
            have habsh : 0 ≤ |h| := abs_nonneg h
            linarith
          exact hadd.trans_lt (mul_lt_mul_of_pos_left hh_lt (by positivity))
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hRle : |R (t - (k : ℝ) * h * T t α)| ≤
        (ε / (2 * ((n : ℝ) * T t α + 1) ^ n)) * |t - (k : ℝ) * h * T t α - t| ^ n :=
      hδ_mem ⟨hdist, hkmem⟩
    have hdiff_le : |t - (k : ℝ) * h * T t α - t| ≤ ((n : ℝ) * T t α + 1) * |h| := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_pos hT]
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
      have habsh : 0 ≤ |h| := abs_nonneg h
      calc (k : ℝ) * |h| * T t α ≤ (n : ℝ) * |h| * T t α := by gcongr
        _ ≤ ((n : ℝ) * T t α + 1) * |h| := by linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_pow]
    have hh_pow : 0 < |h| ^ n := pow_pos (abs_pos.mpr hne) n
    rw [div_lt_iff₀ hh_pow]
    calc |R (t - (k : ℝ) * h * T t α)|
        ≤ (ε / (2 * ((n : ℝ) * T t α + 1) ^ n)) *
            (((n : ℝ) * T t α + 1) * |h|) ^ n :=
          hRle.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hdiff_le n) (by positivity))
      _ = (ε / 2) * |h| ^ n := by
          rw [mul_pow]
          have hne' : ((n : ℝ) * T t α + 1) ^ n ≠ 0 := by positivity
          field_simp [hne']
      _ < ε * |h| ^ n := by linarith [mul_pos hε hh_pow]
  have hR_sum :
      Tendsto (fun h : ℝ ↦
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * R (t - (k : ℝ) * h * T t α)) / h ^ n)
        (genDerivFilter I t) (𝓝 0) := by
    have hsum_eq : ∀ h : ℝ,
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ) * R (t - (k : ℝ) * h * T t α)) / h ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ)) * (R (t - (k : ℝ) * h * T t α) / h ^ n) := by
      intro h
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hsum_eq]
    refine tendsto_finset_sum_zero (Finset.range (n + 1)) fun k hk ↦ ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa using (hR_term k hk').const_mul ((-1 : ℝ) ^ k * ((Nat.choose n k : ℕ) : ℝ))
  have htot := hR_sum.const_add (T t α ^ n * d)
  rw [add_zero] at htot
  rw [hasGenDerivWithinAt_iff]
  refine Tendsto.congr' ?_ htot
  filter_upwards [genDerivFilter_le_nhdsNE I t self_mem_nhdsWithin] with h hh
  rw [genDiffQuot_apply, ← hpoly_quot h hh]
  simp only [R, mul_sub, Finset.sum_sub_distrib, sub_div]
  ring

/-- Value equality for `t:comp` (1) when `HigherDifferentiableWithinAt ⌈α⌉₊ f I t` holds. -/
theorem genDerivWithin_eq_mul_iteratedDerivWithin {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial)
    (ht : t ∈ I) (hT : 0 < T t α) (hf : HigherDifferentiableWithinAt ⌈α⌉₊ f I t) :
    genDerivWithin T α f I t = T t α ^ ⌈α⌉₊ * iteratedDerivWithin ⌈α⌉₊ f I t :=
  (hasGenDerivWithinAt_of_hasHigherDerivWithinAt hα hI hInt ht hT ⟨hf, rfl⟩).genDerivWithin

end ArbitraryOrderBridge

/-! ### 5. Operational Properties and Power Rules (`t:prop` (1)–(6)) -/

section OperationalProperties

/-- Linearity of `HasGenDerivWithinAt` (`t:prop` (1)). -/
theorem hasGenDerivWithinAt_linear_comb {T : ℝ → ℝ → ℝ} {α a b df dg : ℝ}
    {f g : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hf : HasGenDerivWithinAt T α f df I t) (hg : HasGenDerivWithinAt T α g dg I t) :
    HasGenDerivWithinAt T α (fun s ↦ a * f s + b * g s) (a * df + b * dg) I t := by
  rw [hasGenDerivWithinAt_iff] at hf hg ⊢
  refine ((hf.const_mul a).add (hg.const_mul b)).congr fun h ↦ ?_
  simp only [genDiffQuot_apply, mul_add, Finset.sum_add_distrib, add_div]
  congr 1 <;> rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linearity of `genDerivWithin` (`t:prop` (1)). -/
theorem genDerivWithin_linear_comb {T : ℝ → ℝ → ℝ} {α a b : ℝ} {f g : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hf : GenDifferentiableWithinAt T α f I t)
    (hg : GenDifferentiableWithinAt T α g I t) :
    genDerivWithin T α (fun s ↦ a * f s + b * g s) I t =
      a * genDerivWithin T α f I t + b * genDerivWithin T α g I t :=
  (hasGenDerivWithinAt_linear_comb hf.hasGenDerivWithinAt
    hg.hasGenDerivWithinAt).genDerivWithin

/-- Product rule for `HasGenDerivWithinAt` when `α ∈ (0, 1]` (`t:prop` (2)). -/
theorem hasGenDerivWithinAt_mul {T : ℝ → ℝ → ℝ} {α df dg : ℝ} {f g : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T t α)
    (hf : HasGenDerivWithinAt T α f df I t) (hg : HasGenDerivWithinAt T α g dg I t) :
    HasGenDerivWithinAt T α (fun s ↦ f s * g s) (f t * dg + g t * df) I t := by
  rw [hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT] at hf hg ⊢
  have hprod := hf.mul hg
  convert hprod using 1
  field_simp [hT.ne']
  ring

/-- Product rule for `genDerivWithin` when `α ∈ (0, 1]` (`t:prop` (2)). -/
theorem genDerivWithin_mul {T : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T t α) (hf : GenDifferentiableWithinAt T α f I t)
    (hg : GenDifferentiableWithinAt T α g I t) :
    genDerivWithin T α (fun s ↦ f s * g s) I t =
      f t * genDerivWithin T α g I t + g t * genDerivWithin T α f I t :=
  (hasGenDerivWithinAt_mul hα0 hα1 hI hInt ht hT hf.hasGenDerivWithinAt
    hg.hasGenDerivWithinAt).genDerivWithin

/-- Quotient rule for `HasGenDerivWithinAt` when `α ∈ (0, 1]` and `g t ≠ 0` (`t:prop` (3)). -/
theorem hasGenDerivWithinAt_div {T : ℝ → ℝ → ℝ} {α df dg : ℝ} {f g : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T t α)
    (hf : HasGenDerivWithinAt T α f df I t) (hg : HasGenDerivWithinAt T α g dg I t)
    (hg0 : g t ≠ 0) :
    HasGenDerivWithinAt T α (fun s ↦ f s / g s) ((g t * df - f t * dg) / (g t) ^ 2) I t := by
  rw [hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT] at hf hg ⊢
  have hdiv := hf.div hg hg0
  convert hdiv using 1
  field_simp [hT.ne', hg0]

/-- Quotient rule for `genDerivWithin` when `α ∈ (0, 1]` and `g t ≠ 0` (`t:prop` (3)). -/
theorem genDerivWithin_div {T : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T t α) (hf : GenDifferentiableWithinAt T α f I t)
    (hg : GenDifferentiableWithinAt T α g I t) (hg0 : g t ≠ 0) :
    genDerivWithin T α (fun s ↦ f s / g s) I t =
      (g t * genDerivWithin T α f I t - f t * genDerivWithin T α g I t) / (g t) ^ 2 :=
  (hasGenDerivWithinAt_div hα0 hα1 hI hInt ht hT hf.hasGenDerivWithinAt
    hg.hasGenDerivWithinAt hg0).genDerivWithin

/-- Generalized derivative of a constant function vanishes (`t:prop` (4)). -/
theorem hasGenDerivWithinAt_const {T : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α) (c : ℝ)
    (I : Set ℝ) (t : ℝ) :
    HasGenDerivWithinAt T α (fun _ ↦ c) 0 I t := by
  have hne : ⌈α⌉₊ ≠ 0 := (Nat.ceil_pos.mpr hα).ne'
  rw [hasGenDerivWithinAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [genDerivFilter_le_nhdsNE I t self_mem_nhdsWithin] with h _
  rw [genDiffQuot_apply]
  have hsum :
      ∑ k ∈ Finset.range (⌈α⌉₊ + 1),
        (-1 : ℝ) ^ k * ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) * c = 0 := by
    have hid := finite_diff_pow_identity ⌈α⌉₊ 0 (Nat.zero_le _)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne] at hid
    simp only [pow_zero, mul_one] at hid
    calc ∑ k ∈ Finset.range (⌈α⌉₊ + 1), (-1 : ℝ) ^ k * ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) * c
        = c * ∑ k ∈ Finset.range (⌈α⌉₊ + 1), (-1 : ℝ) ^ k * ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = c * 0 := by rw [hid]
      _ = 0 := mul_zero c
  rw [hsum, zero_div]

/-- Value formula for the generalized derivative of a constant (`t:prop` (4)). -/
theorem genDerivWithin_const {T : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α) (c : ℝ) (I : Set ℝ) (t : ℝ) :
    genDerivWithin T α (fun _ ↦ c) I t = 0 :=
  (hasGenDerivWithinAt_const hα c I t).genDerivWithin

private lemma iteratedDeriv_rpow_const_of_pos (m : ℕ) (p : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m (fun s : ℝ ↦ s ^ p) t =
      (∏ i ∈ Finset.range m, (p - (i : ℝ))) * t ^ (p - m) := by
  induction m generalizing p t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hev : (fun y : ℝ ↦ deriv (fun s : ℝ ↦ s ^ p) y) =ᶠ[𝓝 t]
        (fun y : ℝ ↦ p * y ^ (p - 1)) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (p - 1) ht,
      Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have hexp : p - 1 - (m : ℝ) = p - ((m : ℝ) + 1) := by ring
    rw [hexp]
    have hprod :
        ∏ x ∈ Finset.range m, (p - 1 - (x : ℝ)) =
        ∏ x ∈ Finset.range m, (p - ((x : ℝ) + 1)) :=
      Finset.prod_congr rfl fun x _ ↦ by ring
    rw [hprod]
    ring

private lemma gamma_ratio_falling (m : ℕ) {p : ℝ}
    (hp_neg : ∀ k : ℕ, p ≠ -((k + 1 : ℕ) : ℝ))
    (hp_nat : ∀ j : ℕ, j < m → p ≠ (j : ℝ)) :
    Real.Gamma (p - m + 1) ≠ 0 ∧
      Real.Gamma (p + 1) / Real.Gamma (p - m + 1) = ∏ i ∈ Finset.range m, (p - (i : ℝ)) := by
  have hne_neg : ∀ k : ℕ, p - m + 1 ≠ -(k : ℝ) := by
    intro k hk
    by_cases hkm : k + 1 ≤ m
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, m - 1 - k = j := ⟨m - 1 - k, rfl⟩
      have hjm : j < m := by omega
      have hpeq : p = (j : ℝ) := by
        have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
        have hj' : (j : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
          rw [← hj, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        linarith
      exact hp_nat j hjm hpeq
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, k + 1 - m = r + 1 := ⟨k - m, by omega⟩
      have hpeq : p = -((r + 1 : ℕ) : ℝ) := by
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
        have hr' : (r : ℝ) + 1 = (k : ℝ) + 1 - (m : ℝ) := by
          rw [← Nat.cast_add_one, ← hr, Nat.cast_sub (by omega), Nat.cast_add_one]
        push_cast; linarith
      exact hp_neg r hpeq
  have hgne : Real.Gamma (p - m + 1) ≠ 0 := Real.Gamma_ne_zero hne_neg
  refine ⟨hgne, ?_⟩
  have hrec : ∀ q : ℕ, q ≤ m →
      Real.Gamma (p + 1) =
        (∏ i ∈ Finset.range q, (p - (i : ℝ))) * Real.Gamma (p - q + 1) := by
    intro q hqm
    induction q with
    | zero => simp
    | succ q ih =>
      have hq : p - (q : ℝ) ≠ 0 := by
        intro h0
        exact hp_nat q (by omega) (sub_eq_zero.mp h0)
      have hadd : p - (q : ℝ) + 1 = (p - ((q + 1 : ℕ) : ℝ) + 1) + 1 := by
        push_cast; ring
      have hq' : p - ((q + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
        intro h0
        have : p - (q : ℝ) = 0 := by push_cast at h0; linarith
        exact hq this
      rw [ih (Nat.le_of_succ_le hqm), hadd, Real.Gamma_add_one hq',
        Finset.prod_range_succ]
      have : p - ((q + 1 : ℕ) : ℝ) + 1 = p - (q : ℝ) := by push_cast; ring
      rw [this]
      ring
  rw [hrec m le_rfl, mul_div_cancel_right₀ _ hgne]

/-- Power rule (`t:prop` (5)): for `p ∈ ℝ \ ℤ⁻` with `p ∉ {0, ..., ⌈α⌉₊ - 1}`, `t > 0`, and
`t ∈ I`, `Γ(p - ⌈α⌉₊ + 1) ≠ 0` and
`G_T^α(t^p) = (Γ(p + 1) / Γ(p - ⌈α⌉₊ + 1)) * t^(p - ⌈α⌉₊) * T(t, α)^⌈α⌉₊`. -/
theorem hasGenDerivWithinAt_rpow {T : ℝ → ℝ → ℝ} {α p : ℝ} {I : Set ℝ} {t : ℝ}
    (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial) (htI : t ∈ I) (ht : 0 < t)
    (hT : 0 < T t α) (hp_neg : ∀ k : ℕ, p ≠ -((k + 1 : ℕ) : ℝ))
    (hp_nat : ∀ j : ℕ, j < ⌈α⌉₊ → p ≠ (j : ℝ)) :
    Real.Gamma (p - ⌈α⌉₊ + 1) ≠ 0 ∧
      HasGenDerivWithinAt T α (fun s : ℝ ↦ s ^ p)
        ((Real.Gamma (p + 1) / Real.Gamma (p - ⌈α⌉₊ + 1)) * t ^ (p - ⌈α⌉₊) *
          T t α ^ ⌈α⌉₊) I t := by
  obtain ⟨hgne, hratio⟩ := gamma_ratio_falling ⌈α⌉₊ hp_neg hp_nat
  refine ⟨hgne, ?_⟩
  have hsm : ContDiffAt ℝ ⌈α⌉₊ (fun s : ℝ ↦ s ^ p) t :=
    Real.contDiffAt_rpow_const_of_ne ht.ne'
  have hIu : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hInt)
  have hhd : HigherDifferentiableWithinAt ⌈α⌉₊ (fun s : ℝ ↦ s ^ p) I t :=
    higherDifferentiableWithinAt_of_contDiffWithinAt hIu htI hsm.contDiffWithinAt
  have hid : iteratedDerivWithin ⌈α⌉₊ (fun s : ℝ ↦ s ^ p) I t =
      (Real.Gamma (p + 1) / Real.Gamma (p - ⌈α⌉₊ + 1)) * t ^ (p - ⌈α⌉₊) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIu hsm htI, iteratedDeriv_rpow_const_of_pos _ _ ht,
      hratio]
  have hgen := hasGenDerivWithinAt_of_hasHigherDerivWithinAt hα hI hInt htI hT ⟨hhd, hid⟩
  convert hgen using 1
  ring

/-- Polynomial edge case of `t:prop` (5): when `p = j` with `j < ⌈α⌉₊`, `G_T^α(t^j) = 0`. -/
theorem hasGenDerivWithinAt_rpow_nat_lt {T : ℝ → ℝ → ℝ} {α : ℝ} {j : ℕ}
    {I : Set ℝ} {t : ℝ} (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial)
    (htI : t ∈ I) (ht : 0 < t) (hT : 0 < T t α) (hj : j < ⌈α⌉₊) :
    HasGenDerivWithinAt T α (fun s : ℝ ↦ s ^ (j : ℝ)) 0 I t := by
  have hsm : ContDiffAt ℝ ⌈α⌉₊ (fun s : ℝ ↦ s ^ (j : ℝ)) t :=
    Real.contDiffAt_rpow_const_of_ne ht.ne'
  have hIu : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hInt)
  have hhd : HigherDifferentiableWithinAt ⌈α⌉₊ (fun s : ℝ ↦ s ^ (j : ℝ)) I t :=
    higherDifferentiableWithinAt_of_contDiffWithinAt hIu htI hsm.contDiffWithinAt
  have hid : iteratedDerivWithin ⌈α⌉₊ (fun s : ℝ ↦ s ^ (j : ℝ)) I t = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIu hsm htI, iteratedDeriv_rpow_const_of_pos _ _ ht]
    have hzero : ∏ i ∈ Finset.range ⌈α⌉₊, ((j : ℝ) - (i : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_self (j : ℝ))
    rw [hzero, zero_mul]
  have hgen := hasGenDerivWithinAt_of_hasHigherDerivWithinAt hα hI hInt htI hT ⟨hhd, hid⟩
  simpa using hgen

/-- Totalized Gamma-ratio value form of `t:prop` (5) for every `p ∈ ℝ \ ℤ⁻` and `t > 0`. -/
theorem genDerivWithin_rpow_eq_div {T : ℝ → ℝ → ℝ} {α p : ℝ} {I : Set ℝ} {t : ℝ}
    (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial) (htI : t ∈ I) (ht : 0 < t)
    (hT : 0 < T t α) (hp_neg : ∀ k : ℕ, p ≠ -((k + 1 : ℕ) : ℝ)) :
    genDerivWithin T α (fun s : ℝ ↦ s ^ p) I t =
      (Real.Gamma (p + 1) / Real.Gamma (p - ⌈α⌉₊ + 1)) * t ^ (p - ⌈α⌉₊) * T t α ^ ⌈α⌉₊ := by
  by_cases hp_nat : ∀ j : ℕ, j < ⌈α⌉₊ → p ≠ (j : ℝ)
  · exact (hasGenDerivWithinAt_rpow hα hI hInt htI ht hT hp_neg hp_nat).2.genDerivWithin
  · push Not at hp_nat
    obtain ⟨j, hj, rfl⟩ := hp_nat
    rw [(hasGenDerivWithinAt_rpow_nat_lt hα hI hInt htI ht hT hj).genDerivWithin]
    have hγ : Real.Gamma ((j : ℝ) - ⌈α⌉₊ + 1) = 0 := by
      have : (j : ℝ) - ⌈α⌉₊ + 1 = -(((⌈α⌉₊ - 1 - j : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num; ring
      rw [this, Real.Gamma_neg_nat_eq_zero]
    rw [hγ, div_zero, zero_mul, zero_mul]

private lemma iteratedDeriv_zpow_neg_of_ne_zero (m : ℕ) (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    iteratedDeriv m (fun s : ℝ ↦ s ^ (-(n : ℤ))) t =
      (-1 : ℝ) ^ m * (∏ i ∈ Finset.range m, ((n : ℝ) + (i : ℝ))) *
        t ^ (-(n : ℤ) - (m : ℤ)) := by
  induction m generalizing n t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hev : (fun y : ℝ ↦ deriv (fun s : ℝ ↦ s ^ (-(n : ℤ))) y) =ᶠ[𝓝 t]
        (fun y : ℝ ↦ -(n : ℝ) * y ^ (-((n + 1 : ℕ) : ℤ))) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with y hy
      have hd := hasDerivAt_zpow (-(n : ℤ)) y (Or.inl hy)
      rw [hd.deriv]
      push_cast; ring_nf
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (n + 1) ht,
      Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have hexp : (-((n + 1 : ℕ) : ℤ) - (m : ℤ)) = (-(n : ℤ) - ((m + 1 : ℕ) : ℤ)) := by omega
    rw [hexp]
    push_cast
    rw [pow_succ (-1 : ℝ)]
    have hprod :
        ∏ x ∈ Finset.range m, ((n : ℝ) + 1 + (x : ℝ)) =
        ∏ x ∈ Finset.range m, ((n : ℝ) + ((x : ℝ) + 1)) :=
      Finset.prod_congr rfl fun x _ ↦ by ring
    rw [hprod]
    ring

private lemma gamma_rising_ratio (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) ≠ 0 ∧
      Real.Gamma ((n : ℝ) + m) / Real.Gamma (n : ℝ) =
        ∏ i ∈ Finset.range m, ((n : ℝ) + (i : ℝ)) := by
  have hne : Real.Gamma (n : ℝ) ≠ 0 := by
    refine Real.Gamma_ne_zero fun k hk ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨hne, ?_⟩
  have hrec : ∀ q : ℕ,
      Real.Gamma ((n : ℝ) + q) = (∏ i ∈ Finset.range q, ((n : ℝ) + (i : ℝ))) * Real.Gamma n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hpos : (n : ℝ) + q ≠ 0 := by positivity
      have hadd : (n : ℝ) + ((q + 1 : ℕ) : ℝ) = ((n : ℝ) + q) + 1 := by push_cast; ring
      rw [hadd, Real.Gamma_add_one hpos, ih, Finset.prod_range_succ]
      ring
  rw [hrec m, mul_div_cancel_right₀ _ hne]

/-- Negative integer power rule (`t:prop` (6)): for `1 ≤ n` and `t ≠ 0` with `t ∈ I`,
`Γ(n) ≠ 0` and
`G_T^α(t^(-n)) = (-1)^⌈α⌉₊ * (Γ(n + ⌈α⌉₊) / Γ(n)) * t^(-n - ⌈α⌉₊) * T(t, α)^⌈α⌉₊`. -/
theorem hasGenDerivWithinAt_zpow_neg {T : ℝ → ℝ → ℝ} {α : ℝ} {n : ℕ} {I : Set ℝ} {t : ℝ}
    (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial) (htI : t ∈ I) (ht : t ≠ 0)
    (hT : 0 < T t α) (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) ≠ 0 ∧
      HasGenDerivWithinAt T α (fun s : ℝ ↦ s ^ (-(n : ℤ)))
        ((-1 : ℝ) ^ ⌈α⌉₊ * (Real.Gamma ((n : ℝ) + ⌈α⌉₊) / Real.Gamma (n : ℝ)) *
          t ^ (-(n : ℤ) - (⌈α⌉₊ : ℤ)) * T t α ^ ⌈α⌉₊) I t := by
  obtain ⟨hgne, hratio⟩ := gamma_rising_ratio ⌈α⌉₊ hn
  refine ⟨hgne, ?_⟩
  have hsm : ContDiffAt ℝ ⌈α⌉₊ (fun s : ℝ ↦ s ^ (-(n : ℤ))) t := by
    have hinv : (fun s : ℝ ↦ s ^ (-(n : ℤ))) = (fun s : ℝ ↦ (s ^ n)⁻¹) := by
      ext s; simp [zpow_neg]
    rw [hinv]
    exact (contDiffAt_id.pow n).inv (pow_ne_zero n ht)
  have hIu : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hInt)
  have hhd : HigherDifferentiableWithinAt ⌈α⌉₊ (fun s : ℝ ↦ s ^ (-(n : ℤ))) I t :=
    higherDifferentiableWithinAt_of_contDiffWithinAt hIu htI hsm.contDiffWithinAt
  have hid : iteratedDerivWithin ⌈α⌉₊ (fun s : ℝ ↦ s ^ (-(n : ℤ))) I t =
      (-1 : ℝ) ^ ⌈α⌉₊ * (Real.Gamma ((n : ℝ) + ⌈α⌉₊) / Real.Gamma (n : ℝ)) *
        t ^ (-(n : ℤ) - (⌈α⌉₊ : ℤ)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIu hsm htI,
      iteratedDeriv_zpow_neg_of_ne_zero _ _ ht, hratio]
  have hgen := hasGenDerivWithinAt_of_hasHigherDerivWithinAt hα hI hInt htI hT ⟨hhd, hid⟩
  convert hgen using 1
  ring

/-- Positive-domain `Real.rpow` form of `t:prop` (6). -/
theorem hasGenDerivWithinAt_rpow_neg_nat {T : ℝ → ℝ → ℝ} {α : ℝ} {n : ℕ} {I : Set ℝ} {t : ℝ}
    (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial) (htI : t ∈ I) (ht : 0 < t)
    (hT : 0 < T t α) (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) ≠ 0 ∧
      HasGenDerivWithinAt T α (fun s : ℝ ↦ s ^ (-(n : ℝ)))
        ((-1 : ℝ) ^ ⌈α⌉₊ * (Real.Gamma ((n : ℝ) + ⌈α⌉₊) / Real.Gamma (n : ℝ)) *
          t ^ (-(n : ℝ) - ⌈α⌉₊) * T t α ^ ⌈α⌉₊) I t := by
  obtain ⟨hgne, hratio⟩ := gamma_rising_ratio ⌈α⌉₊ hn
  refine ⟨hgne, ?_⟩
  have hsm : ContDiffAt ℝ ⌈α⌉₊ (fun s : ℝ ↦ s ^ (-(n : ℝ))) t :=
    Real.contDiffAt_rpow_const_of_ne ht.ne'
  have hIu : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hInt)
  have hhd : HigherDifferentiableWithinAt ⌈α⌉₊ (fun s : ℝ ↦ s ^ (-(n : ℝ))) I t :=
    higherDifferentiableWithinAt_of_contDiffWithinAt hIu htI hsm.contDiffWithinAt
  have hid : iteratedDerivWithin ⌈α⌉₊ (fun s : ℝ ↦ s ^ (-(n : ℝ))) I t =
      (-1 : ℝ) ^ ⌈α⌉₊ * (Real.Gamma ((n : ℝ) + ⌈α⌉₊) / Real.Gamma (n : ℝ)) *
        t ^ (-(n : ℝ) - ⌈α⌉₊) := by
    have hev : (fun s : ℝ ↦ s ^ (-(n : ℤ))) =ᶠ[𝓝 t] (fun s : ℝ ↦ s ^ (-(n : ℝ))) := by
      filter_upwards [Ioi_mem_nhds ht] with s _
      rw [← Real.rpow_intCast s (-(n : ℤ))]; push_cast; rfl
    rw [iteratedDerivWithin_eq_iteratedDeriv hIu hsm htI, ← hev.iteratedDeriv_eq,
      iteratedDeriv_zpow_neg_of_ne_zero _ _ ht.ne', hratio]
    rw [← Real.rpow_intCast t (-(n : ℤ) - (⌈α⌉₊ : ℤ))]
    push_cast; rfl
  have hgen := hasGenDerivWithinAt_of_hasHigherDerivWithinAt hα hI hInt htI hT ⟨hhd, hid⟩
  convert hgen using 1
  ring

end OperationalProperties

end Papers.arxiv_2606_18291
