module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Space-Time and Spatial Nonlocal Jet Spaces, Reflection, and Variational Lemmas

This module provides the finite-order space-time and purely spatial nonlocal jet spaces,
reflection chain rules, 1D iterated integration-by-parts identities, and fundamental lemmas of
the calculus of variations underlying Section 2 of Pazarci, Ghazanfari, and Gahramanov
(`arXiv:2609.22066v1`).

## Main declarations

* `Papers.arxiv_2609_22066.SpatialJet`, `Papers.arxiv_2609_22066.FieldJet`: finite-order
  spatial and space-time jet fibers for `N`-component real fields of spatial order `n`.
* `Papers.arxiv_2609_22066.timeDeriv`, `Papers.arxiv_2609_22066.spaceIterDeriv`,
  `Papers.arxiv_2609_22066.spatialIterDeriv`, `Papers.arxiv_2609_22066.spaceTimeJet`,
  `Papers.arxiv_2609_22066.spaceTimeJetPair`, `Papers.arxiv_2609_22066.spatialJet`,
  `Papers.arxiv_2609_22066.spatialJetPair`: space-time and spatial derivative and jet maps.
* `Papers.arxiv_2609_22066.timeDeriv_reflect`, `Papers.arxiv_2609_22066.spaceIterDeriv_reflect`,
  `Papers.arxiv_2609_22066.spatialIterDeriv_reflect`: spatial reflection chain rules.
* `Papers.arxiv_2609_22066.integral_comp_neg_eq_self`,
  `Papers.arxiv_2609_22066.integral_mul_comp_neg_eq`,
  `Papers.arxiv_2609_22066.integral_eq_zero_of_odd`,
  `Papers.arxiv_2609_22066.integral_mul_iteratedDeriv_eq_of_schwartz`,
  `Papers.arxiv_2609_22066.integral_mul_iteratedDeriv_eq_of_compactSupport`,
  `Papers.arxiv_2609_22066.integral_mul_iteratedDeriv_reflect_eq_of_compactSupport`: 1D spatial
  reflection and iterated integration-by-parts identities on `ℝ`.
* `Papers.arxiv_2609_22066.eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero`,
  `Papers.arxiv_2609_22066.eq_zero_of_integral_schwartz_mul_eq_zero`,
  `Papers.arxiv_2609_22066.eq_zero_on_Ioo_of_double_integral_compactSupport_eq_zero`: 1D and
  space-time variants of the fundamental lemma of the calculus of variations.
* `Papers.arxiv_2609_22066.contDiff_spaceTimeJetPair`,
  `Papers.arxiv_2609_22066.contDiff_spatialJetPair`,
  `Papers.arxiv_2609_22066.compactSupport_jet_vanish`,
  `Papers.arxiv_2609_22066.compactSupport_spatialJet_vanish`: smoothness and support localization
  for nonlocal space-time and spatial jet pairs under standard Lean axioms.

## Source correspondence

Formalizes the jet, reflection, integration-by-parts, and variational test foundations of
Section 2 (lines 96–160) of
`article_arxiv.tex` (`arXiv:2609.22066v1`):

* Eq. (2): `SpatialJet`, `FieldJet`, `spaceTimeJet`, `spaceTimeJetPair`,
  `spatialJet`, `spatialJetPair`.
* Eqs. (4)–(7) (lines 118–121): `timeDeriv_reflect`, `spaceIterDeriv_reflect`,
  `spatialIterDeriv_reflect`.
* Lines 124–159: `integral_mul_iteratedDeriv_eq_of_compactSupport`,
  `integral_mul_iteratedDeriv_reflect_eq_of_compactSupport`, `integral_mul_comp_neg_eq`,
  `eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero`,
  `eq_zero_on_Ioo_of_double_integral_compactSupport_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval SchwartzMap

namespace Papers.arxiv_2609_22066

/-! ### Space-Time and Spatial Jet Bundles -/

/-- `n`-th order spatial jet fiber `ℝ^{N × (n + 1)}` storing `u^α` (`k = 0`) and `∂_x^k u^α`. -/
abbrev SpatialJet (N n : ℕ) := Fin N → Fin (n + 1) → ℝ

/-- Local space-time field jet fiber `ℝ^N × ℝ^{N × (n + 1)}` pairing `u^α_t` with `SpatialJet`. -/
abbrev FieldJet (N n : ℕ) := (Fin N → ℝ) × SpatialJet N n

/-- First-order partial time derivative `∂_t u^α(x, t)` of `u : ℝ → ℝ → Fin N → ℝ`. -/
def timeDeriv {N : ℕ} (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s α) t

/-- `k`-th partial spatial derivative `∂_x^k u^α(x, t)` of `u : ℝ → ℝ → Fin N → ℝ`. -/
def spaceIterDeriv {N : ℕ} (k : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ u y t α) x

/-- `k`-th spatial derivative `∂_x^k φ^α(x)` of a spatial field `φ : ℝ → Fin N → ℝ`. -/
def spatialIterDeriv {N : ℕ} (k : ℕ) (φ : ℝ → Fin N → ℝ) (α : Fin N) (x : ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ φ y α) x

/-- Local space-time `n`-jet `(u_t(x, t), (u_{kx}(x, t))_{k=0}^n)` of `u` at `(x, t)`. -/
def spaceTimeJet (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) : FieldJet N n :=
  (fun α ↦ timeDeriv u α x t, fun α (k : Fin (n + 1)) ↦ spaceIterDeriv k u α x t)

/-- Combined local and spatially reflected space-time `n`-jet pair `(j^n u(x, t), j^n u(-x, t))`. -/
def spaceTimeJetPair (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    FieldJet N n × FieldJet N n :=
  (spaceTimeJet N n u x t, spaceTimeJet N n u (-x) t)

/-- Local purely spatial `n`-jet `(φ^α_{kx}(x))_{α, k}` of `φ : ℝ → Fin N → ℝ` at `x`. -/
def spatialJet (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) : SpatialJet N n :=
  fun α (k : Fin (n + 1)) ↦ spatialIterDeriv k φ α x

/-- Combined local and spatially reflected spatial `n`-jet pair `(j^n φ(x), j^n φ(-x))`. -/
def spatialJetPair (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) : SpatialJet N n × SpatialJet N n :=
  (spatialJet N n φ x, spatialJet N n φ (-x))

theorem timeDeriv_def {N : ℕ} (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    timeDeriv u α x t = deriv (fun s ↦ u x s α) t := (rfl)
theorem spaceIterDeriv_def {N : ℕ} (k : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    spaceIterDeriv k u α x t = iteratedDeriv k (fun y ↦ u y t α) x := (rfl)
theorem spatialIterDeriv_def {N : ℕ} (k : ℕ) (φ : ℝ → Fin N → ℝ) (α : Fin N) (x : ℝ) :
    spatialIterDeriv k φ α x = iteratedDeriv k (fun y ↦ φ y α) x := (rfl)
theorem spaceTimeJet_def (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    spaceTimeJet N n u x t =
      (fun α ↦ timeDeriv u α x t, fun α (k : Fin (n + 1)) ↦ spaceIterDeriv k u α x t) := (rfl)
theorem spaceTimeJetPair_def (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    spaceTimeJetPair N n u x t = (spaceTimeJet N n u x t, spaceTimeJet N n u (-x) t) := (rfl)
theorem spatialJet_def (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) :
    spatialJet N n φ x = fun α (k : Fin (n + 1)) ↦ spatialIterDeriv k φ α x := (rfl)
theorem spatialJetPair_def (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) :
    spatialJetPair N n φ x = (spatialJet N n φ x, spatialJet N n φ (-x)) := (rfl)

@[simp] theorem spaceIterDeriv_zero {N : ℕ} (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    spaceIterDeriv 0 u α x t = u x t α := by simp only [spaceIterDeriv_def, iteratedDeriv_zero]
@[simp] theorem spaceIterDeriv_one {N : ℕ} (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    spaceIterDeriv 1 u α x t = deriv (fun y ↦ u y t α) x := by
  simp only [spaceIterDeriv_def, iteratedDeriv_one]

/-- Successor formula for `spaceIterDeriv`. -/
theorem spaceIterDeriv_succ {N : ℕ} (k : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    spaceIterDeriv (k + 1) u α x t = deriv (fun y ↦ spaceIterDeriv k u α y t) x := by
  simp only [spaceIterDeriv_def, iteratedDeriv_succ]

@[simp] theorem spatialIterDeriv_zero {N : ℕ} (φ : ℝ → Fin N → ℝ) (α : Fin N) (x : ℝ) :
    spatialIterDeriv 0 φ α x = φ x α := by simp only [spatialIterDeriv_def, iteratedDeriv_zero]
@[simp] theorem spatialIterDeriv_one {N : ℕ} (φ : ℝ → Fin N → ℝ) (α : Fin N) (x : ℝ) :
    spatialIterDeriv 1 φ α x = deriv (fun y ↦ φ y α) x := by
  simp only [spatialIterDeriv_def, iteratedDeriv_one]

/-- Successor formula for `spatialIterDeriv`. -/
theorem spatialIterDeriv_succ {N : ℕ} (k : ℕ) (φ : ℝ → Fin N → ℝ) (α : Fin N) (x : ℝ) :
    spatialIterDeriv (k + 1) φ α x = deriv (fun y ↦ spatialIterDeriv k φ α y) x := by
  simp only [spatialIterDeriv_def, iteratedDeriv_succ]

@[simp] theorem timeDeriv_zero {N : ℕ} (α : Fin N) (x t : ℝ) :
    timeDeriv (0 : ℝ → ℝ → Fin N → ℝ) α x t = 0 := by simp [timeDeriv_def]
@[simp] theorem spaceIterDeriv_zero_field {N : ℕ} (k : ℕ) (α : Fin N) (x t : ℝ) :
    spaceIterDeriv k (0 : ℝ → ℝ → Fin N → ℝ) α x t = 0 := by simp [spaceIterDeriv_def]
@[simp] theorem spatialIterDeriv_zero_field {N : ℕ} (k : ℕ) (α : Fin N) (x : ℝ) :
    spatialIterDeriv k (0 : ℝ → Fin N → ℝ) α x = 0 := by simp [spatialIterDeriv_def]
@[simp] theorem spaceTimeJet_zero (N n : ℕ) (x t : ℝ) : spaceTimeJet N n 0 x t = 0 := by
  ext α k <;> simp [spaceTimeJet_def]
@[simp] theorem spaceTimeJetPair_zero (N n : ℕ) (x t : ℝ) : spaceTimeJetPair N n 0 x t = 0 := by
  ext α k <;> simp [spaceTimeJetPair_def, spaceTimeJet_def]
@[simp] theorem spatialJet_zero (N n : ℕ) (x : ℝ) : spatialJet N n 0 x = 0 := by
  ext α k; simp [spatialJet_def]
@[simp] theorem spatialJetPair_zero (N n : ℕ) (x : ℝ) : spatialJetPair N n 0 x = 0 := by
  ext α k <;> simp [spatialJetPair_def, spatialJet_def]
@[simp] theorem spaceTimeJet_fst (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    (spaceTimeJet N n u x t).1 = fun α ↦ timeDeriv u α x t := (rfl)
@[simp] theorem spaceTimeJet_snd (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    (spaceTimeJet N n u x t).2 = fun α (k : Fin (n + 1)) ↦ spaceIterDeriv k u α x t := (rfl)
@[simp] theorem spaceTimeJetPair_fst (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    (spaceTimeJetPair N n u x t).1 = spaceTimeJet N n u x t := (rfl)
@[simp] theorem spaceTimeJetPair_snd (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    (spaceTimeJetPair N n u x t).2 = spaceTimeJet N n u (-x) t := (rfl)
@[simp] theorem spatialJet_apply (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N)
    (k : Fin (n + 1)) : spatialJet N n φ x α k = spatialIterDeriv k φ α x := (rfl)
@[simp] theorem spatialJetPair_fst (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) :
    (spatialJetPair N n φ x).1 = spatialJet N n φ x := (rfl)
@[simp] theorem spatialJetPair_snd (N n : ℕ) (φ : ℝ → Fin N → ℝ) (x : ℝ) :
    (spatialJetPair N n φ x).2 = spatialJet N n φ (-x) := (rfl)

/-- Evaluating `spaceIterDeriv` at fixed time `t` coincides with `spatialIterDeriv` on `u · t`. -/
theorem spaceIterDeriv_eq_spatialIterDeriv {N : ℕ} (k : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N)
    (x t : ℝ) : spaceIterDeriv k u α x t = spatialIterDeriv k (fun y ↦ u y t) α x := (rfl)

/-- The spatial component of `spaceTimeJet` at time `t` coincides with `spatialJet (u · t)`. -/
theorem spaceTimeJet_snd_eq_spatialJet (N n : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    (spaceTimeJet N n u x t).2 = spatialJet N n (fun y ↦ u y t) x := (rfl)

@[simp] theorem timeDeriv_const_smul {N : ℕ} (c : ℝ) (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N)
    (x t : ℝ) : timeDeriv (c • u) α x t = c * timeDeriv u α x t := by
  simpa only [timeDeriv_def, Pi.smul_apply, smul_eq_mul] using
    deriv_fun_const_smul_field c (fun s ↦ u x s α)

@[simp] theorem spaceIterDeriv_const_smul {N : ℕ} (k : ℕ) (c : ℝ) (u : ℝ → ℝ → Fin N → ℝ)
    (α : Fin N) (x t : ℝ) : spaceIterDeriv k (c • u) α x t = c * spaceIterDeriv k u α x t := by
  simpa only [spaceIterDeriv_def, Pi.smul_apply, smul_eq_mul] using
    iteratedDeriv_fun_const_smul_field c (fun y ↦ u y t α)

@[simp] theorem spatialIterDeriv_const_smul {N : ℕ} (k : ℕ) (c : ℝ) (φ : ℝ → Fin N → ℝ)
    (α : Fin N) (x : ℝ) : spatialIterDeriv k (c • φ) α x = c * spatialIterDeriv k φ α x := by
  simpa only [spatialIterDeriv_def, Pi.smul_apply, smul_eq_mul] using
    iteratedDeriv_fun_const_smul_field c (fun y ↦ φ y α)

@[simp] theorem spaceTimeJet_const_smul (N n : ℕ) (c : ℝ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    spaceTimeJet N n (c • u) x t = c • spaceTimeJet N n u x t := by ext α k <;> simp

@[simp] theorem spaceTimeJetPair_const_smul (N n : ℕ) (c : ℝ) (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) :
    spaceTimeJetPair N n (c • u) x t = c • spaceTimeJetPair N n u x t := by ext α k <;> simp

@[simp] theorem spatialJet_const_smul (N n : ℕ) (c : ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) :
    spatialJet N n (c • φ) x = c • spatialJet N n φ x := by ext α k; simp

@[simp] theorem spatialJetPair_const_smul (N n : ℕ) (c : ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) :
    spatialJetPair N n (c • φ) x = c • spatialJetPair N n φ x := by ext α k <;> simp

/-- Additivity of `timeDeriv` for differentiable space-time fields. -/
theorem timeDeriv_add {N : ℕ} {u v : ℝ → ℝ → Fin N → ℝ} {α : Fin N} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s α) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v x s α) t) :
    timeDeriv (u + v) α x t = timeDeriv u α x t + timeDeriv v α x t := by
  simpa only [timeDeriv_def, Pi.add_apply] using deriv_fun_add hu hv

/-- Additivity of `spaceIterDeriv` for `C^k` space-time fields. -/
theorem spaceIterDeriv_add {N : ℕ} {k : ℕ} {u v : ℝ → ℝ → Fin N → ℝ} {α : Fin N} {x t : ℝ}
    (hu : ContDiffAt ℝ k (fun y ↦ u y t α) x) (hv : ContDiffAt ℝ k (fun y ↦ v y t α) x) :
    spaceIterDeriv k (u + v) α x t = spaceIterDeriv k u α x t + spaceIterDeriv k v α x t := by
  simpa only [spaceIterDeriv_def, Pi.add_apply] using iteratedDeriv_fun_add hu hv

/-- Additivity of `spatialIterDeriv` for `C^k` spatial fields. -/
theorem spatialIterDeriv_add {N : ℕ} {k : ℕ} {φ ψ : ℝ → Fin N → ℝ} {α : Fin N} {x : ℝ}
    (hφ : ContDiffAt ℝ k (fun y ↦ φ y α) x) (hψ : ContDiffAt ℝ k (fun y ↦ ψ y α) x) :
    spatialIterDeriv k (φ + ψ) α x = spatialIterDeriv k φ α x + spatialIterDeriv k ψ α x := by
  simpa only [spatialIterDeriv_def, Pi.add_apply] using iteratedDeriv_fun_add hφ hψ

/-- Additivity of `spaceTimeJet` for `C^{max 1 n}` space-time fields. -/
theorem spaceTimeJet_add (N n : ℕ) {u v : ℝ → ℝ → Fin N → ℝ} {x t : ℝ}
    (hu : ContDiff ℝ (max 1 n) (Function.uncurry u))
    (hv : ContDiff ℝ (max 1 n) (Function.uncurry v)) :
    spaceTimeJet N n (u + v) x t = spaceTimeJet N n u x t + spaceTimeJet N n v x t := by
  ext α k
  · have hα : ∀ w : ℝ → ℝ → Fin N → ℝ, ContDiff ℝ (max 1 n) (Function.uncurry w) →
        DifferentiableAt ℝ (fun s ↦ w x s α) t := fun w hw ↦
      ((((contDiff_pi.mp hw) α).comp (contDiff_const.prodMk contDiff_id)).of_le
        (le_max_left _ _)).differentiable one_ne_zero t
    exact timeDeriv_add (hα u hu) (hα v hv)
  · have hk : ∀ w : ℝ → ℝ → Fin N → ℝ, ContDiff ℝ (max 1 n) (Function.uncurry w) →
        ContDiffAt ℝ k (fun y ↦ w y t α) x := fun w hw ↦
      ((((contDiff_pi.mp hw) α).comp (contDiff_id.prodMk contDiff_const)).of_le
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans (le_max_right _ _))).contDiffAt
    exact spaceIterDeriv_add (hk u hu) (hk v hv)

/-- Additivity of `spaceTimeJetPair` for `C^{max 1 n}` space-time fields. -/
theorem spaceTimeJetPair_add (N n : ℕ) {u v : ℝ → ℝ → Fin N → ℝ} {x t : ℝ}
    (hu : ContDiff ℝ (max 1 n) (Function.uncurry u))
    (hv : ContDiff ℝ (max 1 n) (Function.uncurry v)) :
    spaceTimeJetPair N n (u + v) x t = spaceTimeJetPair N n u x t + spaceTimeJetPair N n v x t := by
  ext α k
  · exact congrFun (congrArg Prod.fst (spaceTimeJet_add N n hu hv)) α
  · exact congrFun (congrFun (congrArg Prod.snd (spaceTimeJet_add N n hu hv)) α) k
  · exact congrFun (congrArg Prod.fst (spaceTimeJet_add N n (x := -x) hu hv)) α
  · exact congrFun (congrFun (congrArg Prod.snd (spaceTimeJet_add N n (x := -x) hu hv)) α) k

/-- Additivity of `spatialJet` for `C^n` spatial fields. -/
theorem spatialJet_add (N n : ℕ) {φ ψ : ℝ → Fin N → ℝ} {x : ℝ}
    (hφ : ContDiff ℝ n φ) (hψ : ContDiff ℝ n ψ) :
    spatialJet N n (φ + ψ) x = spatialJet N n φ x + spatialJet N n ψ x := by
  ext α k
  have hk : ∀ χ : ℝ → Fin N → ℝ, ContDiff ℝ n χ → ContDiffAt ℝ k (fun y ↦ χ y α) x := fun χ hχ ↦
    (((contDiff_pi.mp hχ) α).of_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))).contDiffAt
  exact spatialIterDeriv_add (hk φ hφ) (hk ψ hψ)

/-- Additivity of `spatialJetPair` for `C^n` spatial fields. -/
theorem spatialJetPair_add (N n : ℕ) {φ ψ : ℝ → Fin N → ℝ} {x : ℝ}
    (hφ : ContDiff ℝ n φ) (hψ : ContDiff ℝ n ψ) :
    spatialJetPair N n (φ + ψ) x = spatialJetPair N n φ x + spatialJetPair N n ψ x := by
  ext α k
  · exact congrFun (congrFun (spatialJet_add N n hφ hψ) α) k
  · exact congrFun (congrFun (spatialJet_add N n (x := -x) hφ hψ) α) k

/-! ### Reflection Chain Rules and 1D Integration by Parts -/

/-- Time differentiation commutes with spatial reflection `x ↦ -x`. -/
theorem timeDeriv_reflect {N : ℕ} (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    timeDeriv (fun y s ↦ u (-y) s) α x t = timeDeriv u α (-x) t := (rfl)

/-- Spatial reflection chain rule `∂_x^k (u(-x, t)) = (-1)^k (∂_x^k u)(-x, t)`. -/
theorem spaceIterDeriv_reflect {N : ℕ} (k : ℕ) (u : ℝ → ℝ → Fin N → ℝ) (α : Fin N) (x t : ℝ) :
    spaceIterDeriv k (fun y s ↦ u (-y) s) α x t =
      (-1 : ℝ) ^ k * spaceIterDeriv k u α (-x) t := by
  simp only [spaceIterDeriv_def]
  simpa only [smul_eq_mul] using iteratedDeriv_comp_neg k (fun y ↦ u y t α) x

/-- Spatial reflection chain rule `∂_x^k (φ(-x)) = (-1)^k (∂_x^k φ)(-x)`. -/
theorem spatialIterDeriv_reflect {N : ℕ} (k : ℕ) (φ : ℝ → Fin N → ℝ) (α : Fin N) (x : ℝ) :
    spatialIterDeriv k (fun y ↦ φ (-y)) α x = (-1 : ℝ) ^ k * spatialIterDeriv k φ α (-x) := by
  simp only [spatialIterDeriv_def]
  simpa only [smul_eq_mul] using iteratedDeriv_comp_neg k (fun y ↦ φ y α) x

/-- Invariance of the Bochner integral on `ℝ` under spatial reflection `x ↦ -x`. -/
theorem integral_comp_neg_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := integral_neg_eq_self f volume

/-- Transfer of spatial reflection across a product integrand on `ℝ`:
`∫ x, f(x) g(-x) dx = ∫ x, f(-x) g(x) dx`. -/
theorem integral_mul_comp_neg_eq (f g : ℝ → ℝ) :
    (∫ x : ℝ, f x * g (-x)) = ∫ x : ℝ, f (-x) * g x := by
  simpa only [neg_neg] using integral_comp_neg_eq_self (fun x ↦ f (-x) * g x)

/-- Vanishing of the integral on `ℝ` of an odd function. -/
theorem integral_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hodd : ∀ x : ℝ, f (-x) = -f x) : ∫ x : ℝ, f x = 0 :=
  MeasureTheory.integral_eq_zero_of_odd hodd

private lemma schwartz_iterate_derivCLM_apply (k : ℕ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ((SchwartzMap.derivCLM ℝ ℝ)^[k] f) x = iteratedDeriv k f x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ']
    congr 1

/-- `k`-fold integration by parts on `ℝ` for Schwartz functions `f, g : 𝓢(ℝ, ℝ)`. -/
theorem integral_mul_iteratedDeriv_eq_of_schwartz (k : ℕ) (f g : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ, f x * iteratedDeriv k g x = (-1 : ℝ) ^ k * ∫ x : ℝ, iteratedDeriv k f x * g x := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    have hibp : ∫ x : ℝ, iteratedDeriv k f x * deriv g x =
        -∫ x : ℝ, iteratedDeriv (k + 1) f x * g x := by
      have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul
        ((SchwartzMap.derivCLM ℝ ℝ)^[k] f) g
      have h1 : (⇑((SchwartzMap.derivCLM ℝ ℝ)^[k] f)) = iteratedDeriv k f :=
        funext (schwartz_iterate_derivCLM_apply k f)
      rw [h1, ← iteratedDeriv_succ] at h
      exact h
    calc
      ∫ x : ℝ, f x * iteratedDeriv (k + 1) g x
          = ∫ x : ℝ, f x * iteratedDeriv k (SchwartzMap.derivCLM ℝ ℝ g) x := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            rw [iteratedDeriv_succ']; congr 2
      _ = (-1 : ℝ) ^ k * ∫ x : ℝ, iteratedDeriv k f x * deriv g x := by
            simpa only [SchwartzMap.derivCLM_apply] using ih f (SchwartzMap.derivCLM ℝ ℝ g)
      _ = (-1 : ℝ) ^ k * (-∫ x : ℝ, iteratedDeriv (k + 1) f x * g x) := by rw [hibp]
      _ = (-1 : ℝ) ^ (k + 1) * ∫ x : ℝ, iteratedDeriv (k + 1) f x * g x := by rw [pow_succ]; ring

/-- `k`-fold integration by parts on `ℝ` against a `C^k` compactly supported function `g`. -/
theorem integral_mul_iteratedDeriv_eq_of_compactSupport {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hgsupp : HasCompactSupport g) :
    ∫ x : ℝ, f x * iteratedDeriv k g x = (-1 : ℝ) ^ k * ∫ x : ℝ, iteratedDeriv k f x * g x := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hf_le : ContDiff ℝ k f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hg_succ : ContDiff ℝ ((k : WithTop ℕ∞) + 1) g := by rwa [Nat.cast_add_one] at hg
    have hdg : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg_succ).2.2
    have hfk : ContDiff ℝ 1 (iteratedDeriv k f) := by
      have hf_succ : ContDiff ℝ (1 + (k : WithTop ℕ∞)) f := by
        rw [Nat.cast_add_one, add_comm] at hf; exact hf
      have heq : iteratedDeriv k f =
          fun x ↦ (iteratedFDeriv ℝ k f x) (fun _ : Fin k ↦ (1 : ℝ)) := by
        ext x; rw [iteratedDeriv_eq_iteratedFDeriv]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
        (fun _ : Fin k ↦ (1 : ℝ))).contDiff.comp (hf_succ.iteratedFDeriv_right' (i := k))
    have hibp : ∫ x : ℝ, iteratedDeriv k f x * deriv g x =
        -∫ x : ℝ, iteratedDeriv (k + 1) f x * g x := by
      have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := iteratedDeriv k f) (v := g)
        (fun x _ ↦ (hfk.differentiable one_ne_zero x).hasDerivAt)
        (fun x _ ↦ (hg.differentiable (by positivity) x).hasDerivAt)
        ((hfk.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hgsupp.deriv.mul_left)
        (((hfk.continuous_deriv le_rfl).mul hg.continuous).integrable_of_hasCompactSupport
          hgsupp.mul_left)
        ((hfk.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgsupp.mul_left)
      simpa only [iteratedDeriv_succ] using h
    calc
      ∫ x : ℝ, f x * iteratedDeriv (k + 1) g x
          = ∫ x : ℝ, f x * iteratedDeriv k (deriv g) x := by simp only [iteratedDeriv_succ']
      _ = (-1 : ℝ) ^ k * ∫ x : ℝ, iteratedDeriv k f x * deriv g x := ih hf_le hdg hgsupp.deriv
      _ = (-1 : ℝ) ^ k * (-∫ x : ℝ, iteratedDeriv (k + 1) f x * g x) := by rw [hibp]
      _ = (-1 : ℝ) ^ (k + 1) * ∫ x : ℝ, iteratedDeriv (k + 1) f x * g x := by rw [pow_succ]; ring

/-- `k`-fold integration by parts on `ℝ` against a reflected `C^k` compactly supported function:
`∫ x, f(x) (∂_x^k g)(-x) dx = ∫ x, (∂_x^k f)(x) g(-x) dx`. -/
theorem integral_mul_iteratedDeriv_reflect_eq_of_compactSupport {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hgsupp : HasCompactSupport g) :
    ∫ x : ℝ, f x * iteratedDeriv k g (-x) = ∫ x : ℝ, iteratedDeriv k f x * g (-x) := by
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = (1 : ℝ) := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hchain : ∀ x : ℝ,
      iteratedDeriv k g (-x) = (-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ g (-y)) x := by
    intro x; have h := iteratedDeriv_comp_neg k g x; rw [smul_eq_mul] at h
    calc
      iteratedDeriv k g (-x)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * iteratedDeriv k g (-x) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ g (-y)) x := by rw [mul_assoc, ← h]
  have hibp : ∫ x : ℝ, f x * iteratedDeriv k (fun y ↦ g (-y)) x =
      (-1 : ℝ) ^ k * ∫ x : ℝ, iteratedDeriv k f x * g (-x) :=
    integral_mul_iteratedDeriv_eq_of_compactSupport hf (hg.comp contDiff_neg)
      (hgsupp.comp_homeomorph (Homeomorph.neg ℝ))
  calc
    ∫ x : ℝ, f x * iteratedDeriv k g (-x)
        = ∫ x : ℝ, (-1 : ℝ) ^ k * (f x * iteratedDeriv k (fun y ↦ g (-y)) x) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [hchain x]; ring
    _ = (-1 : ℝ) ^ k * ∫ x : ℝ, f x * iteratedDeriv k (fun y ↦ g (-y)) x := integral_const_mul _ _
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ∫ x : ℝ, iteratedDeriv k f x * g (-x) := by
          rw [hibp, mul_assoc]
    _ = ∫ x : ℝ, iteratedDeriv k f x * g (-x) := by rw [hsq, one_mul]

/-! ### Fundamental Lemma of the Calculus of Variations -/

/-- Fundamental lemma of the calculus of variations on `ℝ` against smooth compactly supported
test functions. -/
theorem eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x : ℝ, f x * g x = 0) :
    ∀ x : ℝ, f x = 0 := by
  have hae : ∀ᵐ x ∂volume, f x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hsupp ↦ by
      simpa only [smul_eq_mul, mul_comm] using h g hg hsupp
  exact fun x ↦ congrFun ((hf.ae_eq_iff_eq volume continuous_zero).mp hae) x

/-- Fundamental lemma of the calculus of variations on `ℝ` against Schwartz test functions. -/
theorem eq_zero_of_integral_schwartz_mul_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ g : 𝓢(ℝ, ℝ), ∫ x : ℝ, f x * g x = 0) : ∀ x : ℝ, f x = 0 := by
  refine eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero hf fun g hg hsupp ↦ ?_
  exact h (hsupp.toSchwartzMap hg)

/-- Space-time fundamental lemma of the calculus of variations on `ℝ × (t₁, t₂)`. -/
theorem eq_zero_on_Ioo_of_double_integral_compactSupport_eq_zero {F : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Ioo t₁ t₂))
    (h : ∀ η : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry η) →
      HasCompactSupport (Function.uncurry η) →
      tsupport (Function.uncurry η) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ →
      ∫ t in t₁..t₂, ∫ x : ℝ, F x t * η x t = 0) :
    ∀ x : ℝ, ∀ t ∈ Set.Ioo t₁ t₂, F x t = 0 := by
  intro x t₀ ht₀
  have ht₁₂ : t₁ < t₂ := ht₀.1.trans ht₀.2
  have hslice_cont : Continuous (fun y : ℝ ↦ F y t₀) :=
    hF.comp_continuous (continuous_id.prodMk continuous_const) fun y ↦ ⟨mem_univ y, ht₀⟩
  refine eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero hslice_cont
    (fun φ hφ hφsupp ↦ ?_) x
  let G : ℝ → ℝ := fun t ↦ ∫ y : ℝ, F y t * φ y
  have hGcont : ContinuousOn G (Set.Ioo t₁ t₂) := by
    refine continuousOn_integral_of_compact_support (f := fun t y ↦ F y t * φ y)
      (s := Set.Ioo t₁ t₂) (k := tsupport φ) (μ := volume) hφsupp.isCompact ?_ ?_
    · exact (hF.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨mem_univ p.2, (Set.mem_prod.mp hp).1⟩).mul
          (hφ.continuous.comp continuous_snd).continuousOn
    · intro t y _ hy; rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hGtest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo t₁ t₂ → ∫ t : ℝ, ψ t • G t = 0 := by
    intro ψ hψ hψsupp hψsub
    let η : ℝ → ℝ → ℝ := fun y t ↦ φ y * ψ t
    have hη_sub : tsupport (Function.uncurry η) ⊆ tsupport φ ×ˢ tsupport ψ := by
      refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport φ).prod (isClosed_tsupport ψ))
      simp only [Function.mem_support, Function.uncurry_def, η, ne_eq, mul_eq_zero, not_or] at hp
      exact ⟨subset_tsupport φ hp.1, subset_tsupport ψ hp.2⟩
    have h0 := h η ((hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd))
      (IsCompact.of_isClosed_subset (hφsupp.isCompact.prod hψsupp.isCompact)
        (isClosed_tsupport (Function.uncurry η)) hη_sub)
      (hη_sub.trans (prod_mono (subset_univ _) hψsub))
    have hinner : ∀ t : ℝ, (∫ y : ℝ, F y t * η y t) = ψ t * G t := fun t ↦ by
      calc
        ∫ y : ℝ, F y t * (φ y * ψ t)
            = ∫ y : ℝ, (F y t * φ y) * ψ t := integral_congr_ae (.of_forall fun y ↦ by ring)
        _ = ψ t * G t := by rw [integral_mul_const, mul_comm]
    simp_rw [hinner] at h0; rw [intervalIntegral.integral_of_le ht₁₂.le] at h0
    have hcompl : ∀ t ∉ Ioc t₁ t₂, ψ t * G t = 0 := fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (Ioo_subset_Ioc_self (hψsub hm)), zero_mul]
    simp_rw [smul_eq_mul]
    rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hGcont.locallyIntegrableOn measurableSet_Ioo) hGtest
  exact Measure.eqOn_open_of_ae_eq (f := G) (g := 0)
    ((ae_restrict_iff' measurableSet_Ioo).mpr hae) isOpen_Ioo hGcont continuousOn_const ht₀

/-! ### Smoothness and Support Localization of Nonlocal Jet Pairs -/

private lemma timeDeriv_eq_fderiv_uncurry {N : ℕ} {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (α : Fin N) (x t : ℝ) :
    timeDeriv u α x t = fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2 α) (x, t) ((0 : ℝ), (1 : ℝ)) := by
  have hα : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2 α) := (contDiff_pi.mp hu) α
  exact ((hα.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
    (hasFDerivAt_prodMk_right x t).hasDerivAt).deriv

private lemma spaceIterDeriv_eq_iteratedFDeriv_uncurry {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (x t : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ f (y, t)) x =
      (iteratedFDeriv ℝ k f (x, t)) (fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ))) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hf_le : ContDiff ℝ k f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hfun : (iteratedDeriv k fun y : ℝ ↦ f (y, t)) =
        fun y : ℝ ↦ (iteratedFDeriv ℝ k f (y, t)) (fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ))) :=
      funext fun y ↦ ih hf_le y
    rw [iteratedDeriv_succ, hfun]
    have hfk : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) := by
      rw [Nat.cast_add_one, add_comm] at hf; exact hf.iteratedFDeriv_right' (i := k)
    let ev : ((ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
        (fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ)))
    have hhd : HasDerivAt
        (fun y : ℝ ↦ (iteratedFDeriv ℝ k f (y, t)) (fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ))))
        (ev (fderiv ℝ (iteratedFDeriv ℝ k f) (x, t) ((1 : ℝ), (0 : ℝ)))) x :=
      ev.hasFDerivAt.comp_hasDerivAt x
        ((hfk.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt x
          (hasFDerivAt_prodMk_left x t).hasDerivAt)
    rw [hhd.deriv]
    simp only [ev, ContinuousMultilinearMap.apply_apply, fderiv_iteratedFDeriv,
      Function.comp_apply, continuousMultilinearCurryLeftEquiv_apply]
    congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- `C^m` smoothness of `timeDeriv u α` for a `C^{m + 1}` space-time field `u`. -/
theorem contDiff_timeDeriv {N : ℕ} {m : ℕ} {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (m + 1) (Function.uncurry u)) (α : Fin N) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ timeDeriv u α p.1 p.2) := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le le_add_self
  have heq : (fun p : ℝ × ℝ ↦ timeDeriv u α p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2 α) p ((0 : ℝ), (1 : ℝ)) :=
    funext fun p ↦ timeDeriv_eq_fderiv_uncurry hu1 α p.1 p.2
  rw [heq]; exact (((contDiff_pi.mp hu) α).fderiv_right le_rfl).clm_apply contDiff_const

/-- `C^m` smoothness of `spaceIterDeriv k u α` for a `C^{k + m}` space-time field `u`. -/
theorem contDiff_spaceIterDeriv {N : ℕ} {k m : ℕ} {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (k + m) (Function.uncurry u)) (α : Fin N) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ spaceIterDeriv k u α p.1 p.2) := by
  have huk : ContDiff ℝ k (Function.uncurry u) := hu.of_le le_self_add
  have heq : (fun p : ℝ × ℝ ↦ spaceIterDeriv k u α p.1 p.2) =
      fun p : ℝ × ℝ ↦ (iteratedFDeriv ℝ k (fun q : ℝ × ℝ ↦ u q.1 q.2 α) p)
        (fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ))) :=
    funext fun p ↦ spaceIterDeriv_eq_iteratedFDeriv_uncurry ((contDiff_pi.mp huk) α) p.1 p.2
  rw [heq]
  have hα : ContDiff ℝ ((m : WithTop ℕ∞) + k) (fun q : ℝ × ℝ ↦ u q.1 q.2 α) := by
    rw [add_comm]; exact (contDiff_pi.mp hu) α
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
    (fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ)))).contDiff.comp (hα.iteratedFDeriv_right' (i := k))

/-- `C^m` smoothness of `spaceTimeJetPair N n u` on `ℝ × ℝ`. -/
theorem contDiff_spaceTimeJetPair {N n m : ℕ} {u : ℝ → ℝ → Fin N → ℝ}
    (hu1 : ContDiff ℝ (m + 1) (Function.uncurry u))
    (hun : ContDiff ℝ (n + m) (Function.uncurry u)) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ spaceTimeJetPair N n u p.1 p.2) := by
  have hjet : ContDiff ℝ m (fun p : ℝ × ℝ ↦ spaceTimeJet N n u p.1 p.2) := by
    refine ContDiff.prodMk (contDiff_pi' fun α ↦ contDiff_timeDeriv hu1 α)
      (contDiff_pi' fun α ↦ contDiff_pi' fun k ↦ ?_)
    have hk : ContDiff ℝ ((k : WithTop ℕ∞) + m) (Function.uncurry u) :=
      hun.of_le (by simpa only [add_comm] using
        add_le_add_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)) (m : WithTop ℕ∞))
    exact contDiff_spaceIterDeriv hk α
  exact hjet.prodMk (hjet.comp (contDiff_fst.neg.prodMk contDiff_snd))

/-- `C^m` smoothness of `spatialIterDeriv k φ α` for a `C^{k + m}` spatial field `φ`. -/
theorem contDiff_spatialIterDeriv {N : ℕ} {k m : ℕ} {φ : ℝ → Fin N → ℝ}
    (hφ : ContDiff ℝ (k + m) φ) (α : Fin N) :
    ContDiff ℝ m (fun x : ℝ ↦ spatialIterDeriv k φ α x) := by
  have hα : ContDiff ℝ ((m : WithTop ℕ∞) + k) (fun y : ℝ ↦ φ y α) := by
    rw [add_comm]; exact (contDiff_pi.mp hφ) α
  have heq : (fun x : ℝ ↦ spatialIterDeriv k φ α x) =
      fun x : ℝ ↦ (iteratedFDeriv ℝ k (fun y : ℝ ↦ φ y α) x) (fun _ : Fin k ↦ (1 : ℝ)) := by
    ext x; rw [spatialIterDeriv_def, iteratedDeriv_eq_iteratedFDeriv]
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
    (fun _ : Fin k ↦ (1 : ℝ))).contDiff.comp (hα.iteratedFDeriv_right' (i := k))

/-- `C^m` smoothness of `spatialJetPair N n φ` for a `C^{n + m}` spatial field `φ`. -/
theorem contDiff_spatialJetPair {N n m : ℕ} {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (n + m) φ) :
    ContDiff ℝ m (fun x : ℝ ↦ spatialJetPair N n φ x) := by
  have hjet : ContDiff ℝ m (fun x : ℝ ↦ spatialJet N n φ x) := by
    refine contDiff_pi' fun α ↦ contDiff_pi' fun k ↦ ?_
    have hk : ContDiff ℝ ((k : WithTop ℕ∞) + m) φ :=
      hφ.of_le (by simpa only [add_comm] using
        add_le_add_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)) (m : WithTop ℕ∞))
    exact contDiff_spatialIterDeriv hk α
  exact hjet.prodMk (hjet.comp contDiff_neg)

/-- Joint continuity of the second-variable partial derivative of a `C^1` map on `ℝ × ℝ`. -/
theorem continuous_deriv_snd_of_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (p.1, s)) p.2) :=
  (contDiff_timeDeriv (u := fun x t (_ : Fin 1) ↦ g (x, t))
    (contDiff_pi' fun _ ↦ hg) ⟨0, zero_lt_one⟩).continuous

/-- Joint continuity of the `k`-th first-variable derivative of a `C^k` map on `ℝ × ℝ`. -/
theorem continuous_iteratedDeriv_fst_of_contDiff {k : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ k g) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ g (y, p.2)) p.1) := by
  have hu : ContDiff ℝ (k + 0) (Function.uncurry fun x t (_ : Fin 1) ↦ g (x, t)) := by
    rw [add_zero]; exact contDiff_pi' fun _ ↦ hg
  exact (contDiff_spaceIterDeriv (k := k) (m := 0) hu ⟨0, zero_lt_one⟩).continuous

/-- Outside a symmetric spatial interval `(-R, R]`, `spaceTimeJetPair N n η` vanishes when `η`
has compact space-time support. -/
theorem compactSupport_jet_vanish {N n : ℕ} {η : ℝ → ℝ → Fin N → ℝ}
    (hηsupp : HasCompactSupport (Function.uncurry η)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x t : ℝ), x ∉ Set.Ioc (-R) R → spaceTimeJetPair N n η x t = 0 := by
  let K : Set (ℝ × ℝ) := tsupport (Function.uncurry η)
  obtain ⟨R₀, hR₀⟩ := (hηsupp.isCompact.image continuous_fst).isBounded.subset_closedBall 0
  refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun x t hx ↦ ?_⟩
  have hnot : ∀ y : ℝ, R₀ < |y| → ∀ s : ℝ, (y, s) ∉ K := fun y hy s hmem ↦ by
    have hdist : dist y 0 ≤ R₀ := by simpa using hR₀ (mem_image_of_mem Prod.fst hmem)
    rw [Real.dist_eq, sub_zero] at hdist; linarith
  have hxR : R₀ < |x| := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith [le_max_right R₀ 0])]; linarith [le_max_left R₀ 0]
    · rw [abs_of_pos (by linarith [le_max_right R₀ 0])]; linarith [le_max_left R₀ 0]
  have hopen : IsOpen {z : ℝ × ℝ | z ∉ K} := (isClosed_tsupport (Function.uncurry η)).isOpen_compl
  have hloc : ∀ y : ℝ, R₀ < |y| → ∀ s : ℝ, spaceTimeJet N n η y s = 0 := by
    intro y hy s
    have hy_ev : (fun z : ℝ ↦ η z s) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (hnot y hy s)] with z hz
      exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) (x := (z, s)) hz
    have hs_ev : (fun r : ℝ ↦ η y r) =ᶠ[𝓝 s] 0 := by
      filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (hnot y hy s)] with r hr
      exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) (x := (y, r)) hr
    ext α k
    · have hs_α : (fun r : ℝ ↦ η y r α) =ᶠ[𝓝 s] 0 := hs_ev.mono fun r hr ↦ congrFun hr α
      simp only [spaceTimeJet_fst, timeDeriv_def, Prod.fst_zero, Pi.zero_apply]
      rw [hs_α.deriv_eq, deriv_zero, Pi.zero_apply]
    · have hy_α : (fun z : ℝ ↦ η z s α) =ᶠ[𝓝 y] 0 := hy_ev.mono fun z hz ↦ congrFun hz α
      simp only [spaceTimeJet_snd, spaceIterDeriv_def, Prod.snd_zero, Pi.zero_apply]
      rw [hy_α.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  ext α k
  · exact congrFun (congrArg Prod.fst (hloc x hxR t)) α
  · exact congrFun (congrFun (congrArg Prod.snd (hloc x hxR t)) α) k
  · exact congrFun (congrArg Prod.fst (hloc (-x) (by simpa [abs_neg] using hxR) t)) α
  · exact congrFun (congrFun (congrArg Prod.snd (hloc (-x) (by simpa [abs_neg] using hxR) t)) α) k

/-- Outside a symmetric spatial interval `(-R, R]`, `spatialJetPair N n η` vanishes when `η`
has compact spatial support. -/
theorem compactSupport_spatialJet_vanish {N n : ℕ} {η : ℝ → Fin N → ℝ}
    (hηsupp : HasCompactSupport η) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, x ∉ Set.Ioc (-R) R → spatialJetPair N n η x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hηsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun x hx ↦ ?_⟩
  have hnot : ∀ y : ℝ, R₀ < |y| → y ∉ tsupport η := fun y hy hmem ↦ by
    have hdist : dist y 0 ≤ R₀ := hR₀ hmem
    rw [Real.dist_eq, sub_zero] at hdist; linarith
  have hxR : R₀ < |x| := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith [le_max_right R₀ 0])]; linarith [le_max_left R₀ 0]
    · rw [abs_of_pos (by linarith [le_max_right R₀ 0])]; linarith [le_max_left R₀ 0]
  have hopen : IsOpen {z : ℝ | z ∉ tsupport η} := (isClosed_tsupport η).isOpen_compl
  have hloc : ∀ y : ℝ, R₀ < |y| → spatialJet N n η y = 0 := by
    intro y hy
    have hy_ev : η =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds (hnot y hy)] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    ext α k
    have hy_α : (fun z : ℝ ↦ η z α) =ᶠ[𝓝 y] 0 := hy_ev.mono fun z hz ↦ congrFun hz α
    simp only [spatialJet_apply, spatialIterDeriv_def, Pi.zero_apply]
    rw [hy_α.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  ext α k
  · exact congrFun (congrFun (hloc x hxR) α) k
  · exact congrFun (congrFun (hloc (-x) (by simpa [abs_neg] using hxR)) α) k

/-- Continuity of a parametric integral `a ↦ ∫ x : ℝ, f a x` vanishing outside `[-R, R]`. -/
theorem continuous_integral_of_vanish_outside_Icc {α : Type*} [TopologicalSpace α]
    {f : α → ℝ → ℝ} {R : ℝ} (hfc : Continuous (Function.uncurry f))
    (hvan : ∀ a x, x ∉ Set.Icc (-R) R → f a x = 0) : Continuous (fun a ↦ ∫ x : ℝ, f a x) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support isCompact_Icc hfc.continuousOn
    fun a x _ hx ↦ hvan a x hx

end Papers.arxiv_2609_22066
