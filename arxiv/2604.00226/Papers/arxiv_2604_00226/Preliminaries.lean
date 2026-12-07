module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Analysis.Variational.MoscoConvergence
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Preliminaries for Risk-Averse Optimization with Rockafellian Relaxation

This module formalizes the standing assumptions, weak-sequential lower semicontinuity of indicator
functionals, positive-part functions, weak convergence and reflexivity on product Banach spaces,
weak-strong `Γ`-convergence, preservation of minimizing sequences under Mosco and weak-strong
`Γ`-convergence, and Rockafellian perturbations for risk-averse PDE-constrained optimization under
distributional uncertainty (`arXiv:2604.00226v2`).

## Main declarations

* `Papers.«arxiv-2604.00226».SolutionMapAssump`,
  `Papers.«arxiv-2604.00226».WeakSolutionMapAssump`,
  `Papers.«arxiv-2604.00226».SolutionMapAssump.toWeakSolutionMapAssump`,
  `Papers.«arxiv-2604.00226».ObjectiveAssump`.
* `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_erealIndicator`,
  `Papers.«arxiv-2604.00226».posPart`,
  `Papers.«arxiv-2604.00226».posPart_eq_half_abs_add`,
  `Papers.«arxiv-2604.00226».posPart_le_liminf_of_le_liminf`,
  `Papers.«arxiv-2604.00226».erealPosPart`,
  `Papers.«arxiv-2604.00226».erealPosPart_le_liminf_of_le_liminf`.
* `Papers.«arxiv-2604.00226».tendsto_toWeakSpace_prod_iff`,
  `Papers.«arxiv-2604.00226».surjective_inclusionInDoubleDual_prod`,
  `Papers.«arxiv-2604.00226».tendsto_toWeakSpace_real_iff`.
* `Papers.«arxiv-2604.00226».TendstoWeakStrongGamma`,
  `Papers.«arxiv-2604.00226».TendstoWeakStrongGamma.toTendstoGamma`,
  `Papers.«arxiv-2604.00226».TendstoWeakStrongGamma.isMinOn_univ_of_tendsto`,
  `Papers.«arxiv-2604.00226».tendstoWeakStrongGamma_of_tendstoMosco`,
  `Papers.«arxiv-2604.00226».tendstoMosco_prod_isMinOn_univ_of_tendsto`,
  `Papers.«arxiv-2604.00226».witness_isMinOn_univ_of_tendsto`.
* `Papers.«arxiv-2604.00226».IsRockafellian`,
  `Papers.«arxiv-2604.00226».IsRockafellian.isMinOn_of_eq_top_of_ne`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`), Assumption 2.1:
  `Papers.«arxiv-2604.00226».SolutionMapAssump`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 5.1: `Papers.«arxiv-2604.00226».WeakSolutionMapAssump`,
  `Papers.«arxiv-2604.00226».SolutionMapAssump.toWeakSolutionMapAssump`.
* `Preprint.tex` (`arXiv:2604.00226v2`), Assumption 2.2:
  `TauCeti.IsProper`, `Papers.«arxiv-2604.00226».ObjectiveAssump`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (2.1):
  `Papers.«arxiv-2604.00226».posPart_le_liminf_of_le_liminf`,
  `Papers.«arxiv-2604.00226».erealPosPart_le_liminf_of_le_liminf`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Definition 2.1: `TauCeti.TendstoMosco`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Definition 2.2:
  `Papers.«arxiv-2604.00226».TendstoWeakStrongGamma`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Proposition 2.1:
  `Papers.«arxiv-2604.00226».TendstoWeakStrongGamma.isMinOn_univ_of_tendsto`,
  `Papers.«arxiv-2604.00226».tendstoMosco_prod_isMinOn_univ_of_tendsto`,
  `Papers.«arxiv-2604.00226».witness_isMinOn_univ_of_tendsto`.
* `Preprint.tex` (`arXiv:2604.00226v2`), Section 2 (Rockafellian
  definition): `Papers.«arxiv-2604.00226».IsRockafellian`,
  `Papers.«arxiv-2604.00226».IsRockafellian.isMinOn_of_eq_top_of_ne`.

## Source notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2604_00226

/-! ### Standing assumptions -/

section SolutionMapAssumptions

variable {Ξ Z U : Type*} [NormedAddCommGroup Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace Ξ] [MeasurableSpace U]

/-- Measurability and strong-weak sequential continuity assumptions on a parameter-to-state
solution map `s : Ξ → Z → U`. -/
structure SolutionMapAssump (s : Ξ → Z → U) : Prop where
  /-- For every fixed control `z : Z`, the map `ξ ↦ s ξ z` is measurable. -/
  measurable_fst : ∀ z : Z, Measurable (fun ξ ↦ s ξ z)
  /-- Joint sequential continuity from strong convergence in `Ξ` and weak convergence in `Z` to
  weak convergence in `U`. -/
  weak_tendsto : ∀ {ξ_n : ℕ → Ξ} {ξ : Ξ} {z_n : ℕ → Z} {z : Z},
    Tendsto ξ_n atTop (𝓝 ξ) →
    Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)) →
    Tendsto (fun n ↦ toWeakSpace ℝ U (s (ξ_n n) (z_n n))) atTop (𝓝 (toWeakSpace ℝ U (s ξ z)))

/-- Weakened measurability and `μ`-almost-everywhere weak-to-weak sequential continuity assumptions
on a solution map `s : Ξ → Z → U` when only the probability distribution is corrupted. -/
structure WeakSolutionMapAssump (μ : Measure Ξ) (s : Ξ → Z → U) : Prop where
  /-- For every fixed control `z : Z`, the map `ξ ↦ s ξ z` is measurable. -/
  measurable_fst : ∀ z : Z, Measurable (fun ξ ↦ s ξ z)
  /-- Along any weakly convergent sequence `z_n ⇀ z` in `Z`, `s ξ (z_n n) ⇀ s ξ z` in `U` for
  `μ`-almost every `ξ : Ξ`. -/
  ae_weak_tendsto : ∀ {z_n : ℕ → Z} {z : Z},
    Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)) →
    ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ toWeakSpace ℝ U (s ξ (z_n n))) atTop (𝓝 (toWeakSpace ℝ U (s ξ z)))

/-- Strong-weak sequential continuity of `s` implies almost-everywhere weak-to-weak continuity for
fixed sample points with respect to any measure `μ` on `Ξ`. -/
theorem SolutionMapAssump.toWeakSolutionMapAssump {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (μ : Measure Ξ) : WeakSolutionMapAssump μ s where
  measurable_fst := hs.measurable_fst
  ae_weak_tendsto hz := Eventually.of_forall fun _ ↦ hs.weak_tendsto tendsto_const_nhds hz

end SolutionMapAssumptions

section ObjectiveAssumptions

variable {Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Standing assumptions on the objective components `f₀ : Z → EReal` and `g : U → EReal`: `f₀` is
proper and both `f₀` and `g` are sequentially weakly lower semicontinuous. -/
structure ObjectiveAssump (f₀ : Z → EReal) (g : U → EReal) : Prop where
  /-- The control-dependent objective `f₀` is proper. -/
  proper_f₀ : TauCeti.IsProper f₀
  /-- The control-dependent objective `f₀` is sequentially weakly lower semicontinuous. -/
  weakLsc_f₀ : TauCeti.IsWeakSeqLowerSemicontinuous f₀
  /-- The state-dependent objective `g` is sequentially weakly lower semicontinuous. -/
  weakLsc_g : TauCeti.IsWeakSeqLowerSemicontinuous g

end ObjectiveAssumptions

/-! ### Indicator function and positive part -/

section IndicatorAndPositivePart

/-- If `S` is sequentially weakly closed in a real seminormed space, then its extended-real
indicator function `TauCeti.erealIndicator S` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_erealIndicator {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : TauCeti.IsWeakSeqClosed S) :
    TauCeti.IsWeakSeqLowerSemicontinuous (TauCeti.erealIndicator S) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro x u hu
  by_cases hx : x ∈ S
  · rw [TauCeti.erealIndicator_of_mem hx]
    exact le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun _ ↦ TauCeti.erealIndicator_nonneg S _)
  · rw [TauCeti.erealIndicator_of_notMem hx]
    have hnot : ∀ᶠ n in atTop, u n ∉ S := by
      by_contra h
      rw [Filter.not_eventually] at h
      obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop (by simpa using h)
      exact hx (TauCeti.isWeakSeqClosed_iff.mp hS hφ_mem (hu.comp hφ_mono.tendsto_atTop))
    have htop : ∀ᶠ n in atTop, TauCeti.erealIndicator S (u n) = ⊤ :=
      hnot.mono fun _ hn ↦ TauCeti.erealIndicator_of_notMem hn
    rw [liminf_congr htop, liminf_const]

/-- The real positive-part function `x ↦ max 0 x`. -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Definitional formula for `posPart x`. -/
theorem posPart_def (x : ℝ) : posPart x = max 0 x := by rfl

/-- Algebraic expression `posPart x = (|x| + x) / 2` for the real positive part. -/
theorem posPart_eq_half_abs_add (x : ℝ) : posPart x = (|x| + x) / 2 := by
  rw [posPart_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, abs_of_nonneg hx]; ring
  · rw [max_eq_left hx, abs_of_nonpos hx]; ring

/-- The real positive part is nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by
  rw [posPart_def]; exact le_max_left 0 x

/-- The real positive part is monotone. -/
theorem posPart_mono : Monotone posPart := fun _ _ h ↦ by
  rw [posPart_def, posPart_def]; exact max_le_max le_rfl h

/-- The real positive part is continuous. -/
theorem continuous_posPart : Continuous posPart := by
  have h : posPart = fun x : ℝ ↦ max 0 x := funext posPart_def
  rw [h]
  exact continuous_const.max continuous_id

/-- The extended-real positive-part function `x ↦ max 0 x`. -/
noncomputable def erealPosPart (x : EReal) : EReal := max 0 x

/-- Definitional formula for `erealPosPart x`. -/
theorem erealPosPart_def (x : EReal) : erealPosPart x = max 0 x := by rfl

@[simp, grind =]
theorem erealPosPart_coe (r : ℝ) : erealPosPart (r : EReal) = (posPart r : EReal) := by
  rw [erealPosPart_def, posPart_def]
  rcases le_total 0 r with hr | hr
  · rw [max_eq_right hr, max_eq_right (EReal.coe_nonneg.mpr hr)]
  · rw [max_eq_left hr, max_eq_left (EReal.coe_nonpos.mpr hr), EReal.coe_zero]

/-- The extended-real positive part is nonnegative. -/
theorem erealPosPart_nonneg (x : EReal) : 0 ≤ erealPosPart x := by
  rw [erealPosPart_def]; exact le_max_left 0 x

/-- The extended-real positive part is monotone. -/
theorem erealPosPart_mono : Monotone erealPosPart := fun _ _ h ↦ by
  rw [erealPosPart_def, erealPosPart_def]; exact max_le_max le_rfl h

/-- Monotone lower semicontinuity of the extended-real positive part under `liminf`: if
`x ≤ liminf u atTop`, then `erealPosPart x ≤ liminf (fun n ↦ erealPosPart (u n)) atTop`. -/
theorem erealPosPart_le_liminf_of_le_liminf {x : EReal} {u : ℕ → EReal}
    (hx : x ≤ liminf u atTop) :
    erealPosPart x ≤ liminf (fun n ↦ erealPosPart (u n)) atTop := by
  rw [erealPosPart_def]
  refine max_le ?_ ?_
  · exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ erealPosPart_nonneg _)
  · exact hx.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ by
      rw [erealPosPart_def]; exact le_max_right 0 (u n)))

/-- Lower semicontinuity of the real positive part under `liminf`: if
`(x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop`, then
`(posPart x : EReal) ≤ liminf (fun n ↦ (posPart (u n) : EReal)) atTop`. -/
theorem posPart_le_liminf_of_le_liminf {x : ℝ} {u : ℕ → ℝ}
    (hx : (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop) :
    (posPart x : EReal) ≤ liminf (fun n ↦ (posPart (u n) : EReal)) atTop := by
  simpa only [erealPosPart_coe] using erealPosPart_le_liminf_of_le_liminf hx

end IndicatorAndPositivePart

/-! ### Weak convergence on products and reflexivity of products -/

section ProductWeakAndReflexivity

/-- Weak convergence in a Cartesian product `X × Y` of real seminormed spaces is equivalent to
weak convergence of both coordinates. -/
theorem tendsto_toWeakSpace_prod_iff {X Y α : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter α} {p : α → X × Y} {p₀ : X × Y} :
    Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (p n)) l (𝓝 (toWeakSpace ℝ (X × Y) p₀)) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ X (p n).1) l (𝓝 (toWeakSpace ℝ X p₀.1)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ Y (p n).2) l (𝓝 (toWeakSpace ℝ Y p₀.2)) := by
  simp only [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h ↦ ⟨fun f ↦ ?_, fun g ↦ ?_⟩, fun ⟨hX, hY⟩ φ ↦ ?_⟩
  · simpa using h (f.comp (ContinuousLinearMap.fst ℝ X Y))
  · simpa using h (g.comp (ContinuousLinearMap.snd ℝ X Y))
  · have hdecomp (q : X × Y) :
        φ q = (φ.comp (ContinuousLinearMap.inl ℝ X Y)) q.1 +
          (φ.comp (ContinuousLinearMap.inr ℝ X Y)) q.2 := by
      simp [← map_add]
    simp_rw [hdecomp]
    exact (hX (φ.comp (ContinuousLinearMap.inl ℝ X Y))).add
      (hY (φ.comp (ContinuousLinearMap.inr ℝ X Y)))

/-- The Cartesian product of two reflexive real seminormed spaces is reflexive: if the canonical
embeddings of `X` and `Y` into their double duals are surjective, then so is the canonical
embedding of `X × Y` into its double dual. -/
theorem surjective_inclusionInDoubleDual_prod {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  intro Φ
  let ΦX : StrongDual ℝ (StrongDual ℝ X) :=
    Φ.comp ((ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip (ContinuousLinearMap.fst ℝ X Y))
  let ΦY : StrongDual ℝ (StrongDual ℝ Y) :=
    Φ.comp ((ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip (ContinuousLinearMap.snd ℝ X Y))
  obtain ⟨x, hx⟩ := hX ΦX
  obtain ⟨y, hy⟩ := hY ΦY
  refine ⟨(x, y), ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hφ : φ = (φ.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y) +
      (φ.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y) := by
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp [← map_add]
  have hx' := DFunLike.congr_fun hx (φ.comp (ContinuousLinearMap.inl ℝ X Y))
  have hy' := DFunLike.congr_fun hy (φ.comp (ContinuousLinearMap.inr ℝ X Y))
  calc NormedSpace.inclusionInDoubleDual ℝ (X × Y) (x, y) φ
      = φ (x, y) := rfl
    _ = φ (x, 0) + φ (0, y) := by rw [← map_add]; simp
    _ = Φ ((φ.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y)) +
          Φ ((φ.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y)) := by
        simpa [ΦX, ΦY] using congrArg₂ (· + ·) hx' hy'
    _ = Φ φ := by rw [← map_add, ← hφ]

/-- Weak convergence in `ℝ` is equivalent to standard convergence in `ℝ`. -/
theorem tendsto_toWeakSpace_real_iff {α : Type*} {l : Filter α} {γ : α → ℝ} {γ₀ : ℝ} :
    Tendsto (fun n ↦ toWeakSpace ℝ ℝ (γ n)) l (𝓝 (toWeakSpace ℝ ℝ γ₀)) ↔
      Tendsto γ l (𝓝 γ₀) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h ↦ by simpa using h (ContinuousLinearMap.id ℝ ℝ), fun h f ↦ ?_⟩
  exact (f.continuous.tendsto γ₀).comp h

end ProductWeakAndReflexivity

/-! ### Weak-strong `Γ`-convergence and preservation of minimizing sequences -/

section WeakStrongGamma

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]

/-- A sequence of extended-real functionals `Φ : ℕ → X × Y → EReal` *weak-strong `Γ`-converges*
to `φ : X × Y → EReal` if:
1. (strong recovery sequence) every `p : X × Y` is the strong limit of a sequence `u : ℕ → X × Y`
   with `limsup (fun n ↦ Φ n (u n)) atTop ≤ φ p`; and
2. (weak-strong `liminf` inequality) `φ (x, y) ≤ liminf (fun n ↦ Φ n (u n, v n)) atTop` whenever
   `u_n ⇀ x` weakly in `X` and `v_n → y` strongly in `Y`. -/
def TendstoWeakStrongGamma (Φ : ℕ → X × Y → EReal) (φ : X × Y → EReal) : Prop :=
  (∀ p : X × Y, ∃ u : ℕ → X × Y,
    Tendsto u atTop (𝓝 p) ∧ limsup (fun n ↦ Φ n (u n)) atTop ≤ φ p) ∧
  (∀ (x : X) (y : Y) (u : ℕ → X) (v : ℕ → Y),
    Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
    Tendsto v atTop (𝓝 y) →
    φ (x, y) ≤ liminf (fun n ↦ Φ n (u n, v n)) atTop)

/-- Definitional characterization of `TendstoWeakStrongGamma Φ φ`. -/
theorem tendstoWeakStrongGamma_def (Φ : ℕ → X × Y → EReal) (φ : X × Y → EReal) :
    TendstoWeakStrongGamma Φ φ ↔
      (∀ p : X × Y, ∃ u : ℕ → X × Y,
        Tendsto u atTop (𝓝 p) ∧ limsup (fun n ↦ Φ n (u n)) atTop ≤ φ p) ∧
      (∀ (x : X) (y : Y) (u : ℕ → X) (v : ℕ → Y),
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto v atTop (𝓝 y) →
        φ (x, y) ≤ liminf (fun n ↦ Φ n (u n, v n)) atTop) := Iff.rfl

/-- Simp characterization of `TendstoWeakStrongGamma Φ φ`. -/
@[simp, grind =]
theorem tendstoWeakStrongGamma_iff {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} :
    TendstoWeakStrongGamma Φ φ ↔
      (∀ p : X × Y, ∃ u : ℕ → X × Y,
        Tendsto u atTop (𝓝 p) ∧ limsup (fun n ↦ Φ n (u n)) atTop ≤ φ p) ∧
      (∀ (x : X) (y : Y) (u : ℕ → X) (v : ℕ → Y),
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto v atTop (𝓝 y) →
        φ (x, y) ≤ liminf (fun n ↦ Φ n (u n, v n)) atTop) := Iff.rfl

/-- Strong recovery sequence property of weak-strong `Γ`-convergence. -/
theorem TendstoWeakStrongGamma.exists_tendsto_limsup_le
    {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} (h : TendstoWeakStrongGamma Φ φ) (p : X × Y) :
    ∃ u : ℕ → X × Y, Tendsto u atTop (𝓝 p) ∧ limsup (fun n ↦ Φ n (u n)) atTop ≤ φ p := h.1 p

/-- Weak-strong `liminf` inequality of weak-strong `Γ`-convergence. -/
theorem TendstoWeakStrongGamma.le_liminf
    {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} (h : TendstoWeakStrongGamma Φ φ)
    {x : X} {y : Y} {u : ℕ → X} {v : ℕ → Y}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hv : Tendsto v atTop (𝓝 y)) :
    φ (x, y) ≤ liminf (fun n ↦ Φ n (u n, v n)) atTop := h.2 x y u v hu hv

/-- Weak-strong `Γ`-convergence on `X × Y` implies strong `Γ`-convergence on `X × Y`. -/
theorem TendstoWeakStrongGamma.toTendstoGamma
    {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} (h : TendstoWeakStrongGamma Φ φ) :
    TauCeti.TendstoGamma Φ φ where
  le_liminf p u hu := by
    have h1 : Tendsto (fun n ↦ toWeakSpace ℝ X (u n).1) atTop (𝓝 (toWeakSpace ℝ X p.1)) :=
      ((toWeakSpaceCLM ℝ X).continuous.tendsto p.1).comp
        (continuous_fst.continuousAt.tendsto.comp hu)
    have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp hu
    simpa only [Prod.mk.eta] using h.le_liminf h1 h2
  exists_tendsto_limsup_le := h.exists_tendsto_limsup_le

/-- Weak-strong `Γ`-convergence preserves global minimizers along weak-strong convergent
sequences of minimizers. -/
theorem TendstoWeakStrongGamma.isMinOn_univ_of_tendsto
    {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} (h : TendstoWeakStrongGamma Φ φ)
    {x_n : ℕ → X} {y_n : ℕ → Y} {xStar : X} {yStar : Y}
    (hmin : ∀ n, IsMinOn (Φ n) univ (x_n n, y_n n))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ X (x_n n)) atTop (𝓝 (toWeakSpace ℝ X xStar)))
    (hy : Tendsto y_n atTop (𝓝 yStar)) :
    IsMinOn φ univ (xStar, yStar) := fun p _ ↦ by
  obtain ⟨u, -, hle⟩ := h.exists_tendsto_limsup_le p
  calc φ (xStar, yStar) ≤ liminf (fun n ↦ Φ n (x_n n, y_n n)) atTop := h.le_liminf hx hy
    _ ≤ liminf (fun n ↦ Φ n (u n)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ hmin n (mem_univ (u n)))
    _ ≤ limsup (fun n ↦ Φ n (u n)) atTop := liminf_le_limsup
    _ ≤ φ p := hle

section NormedSpaceY

variable [NormedSpace ℝ Y]

/-- Mosco convergence on `X × Y` implies weak-strong `Γ`-convergence on `X × Y`. -/
theorem tendstoWeakStrongGamma_of_tendstoMosco
    {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} (h : TauCeti.TendstoMosco Φ φ) :
    TendstoWeakStrongGamma Φ φ := by
  refine ⟨h.exists_tendsto_limsup_le, fun x y u v hu hv ↦ ?_⟩
  have hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (v n)) atTop (𝓝 (toWeakSpace ℝ Y y)) :=
    ((toWeakSpaceCLM ℝ Y).continuous.tendsto y).comp hv
  have huv_weak : Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (u n, v n)) atTop
      (𝓝 (toWeakSpace ℝ (X × Y) (x, y))) :=
    tendsto_toWeakSpace_prod_iff.mpr ⟨hu, hv_weak⟩
  exact h.le_liminf huv_weak

/-- Mosco convergence on `X × Y` preserves global minimizers along weakly convergent sequences
of minimizers. -/
theorem tendstoMosco_prod_isMinOn_univ_of_tendsto
    {Φ : ℕ → X × Y → EReal} {φ : X × Y → EReal} (h : TauCeti.TendstoMosco Φ φ)
    {x_n : ℕ → X} {y_n : ℕ → Y} {xStar : X} {yStar : Y}
    (hmin : ∀ n, IsMinOn (Φ n) univ (x_n n, y_n n))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ X (x_n n)) atTop (𝓝 (toWeakSpace ℝ X xStar)))
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ Y (y_n n)) atTop (𝓝 (toWeakSpace ℝ Y yStar))) :
    IsMinOn φ univ (xStar, yStar) := fun p _ ↦ by
  obtain ⟨u, -, hle⟩ := h.exists_tendsto_limsup_le p
  have hxy : Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (x_n n, y_n n)) atTop
      (𝓝 (toWeakSpace ℝ (X × Y) (xStar, yStar))) :=
    tendsto_toWeakSpace_prod_iff.mpr ⟨hx, hy⟩
  calc φ (xStar, yStar) ≤ liminf (fun n ↦ Φ n (x_n n, y_n n)) atTop := h.le_liminf hxy
    _ ≤ liminf (fun n ↦ Φ n (u n)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ hmin n (mem_univ (u n)))
    _ ≤ limsup (fun n ↦ Φ n (u n)) atTop := liminf_le_limsup
    _ ≤ φ p := hle

end NormedSpaceY

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 2.1
(`TendstoWeakStrongGamma.isMinOn_univ_of_tendsto`) on `(ℝ × ℝ) × (ℝ × ℝ)`, using the coercive
quadratic objective `φ(x, y) = x₁² + x₂² + y₁² + y₂²` and constant sequence `((0, 0), (0, 0))`. -/
theorem witness_isMinOn_univ_of_tendsto :
    let φ : (ℝ × ℝ) × (ℝ × ℝ) → EReal :=
      fun p ↦ ((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 : ℝ) : EReal)
    let Φ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → EReal := fun _ ↦ φ
    let x_n : ℕ → ℝ × ℝ := fun _ ↦ (0, 0)
    let y_n : ℕ → ℝ × ℝ := fun _ ↦ (0, 0)
    TendstoWeakStrongGamma Φ φ ∧
      (∀ n, IsMinOn (Φ n) univ (x_n n, y_n n)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (ℝ × ℝ) (x_n n)) atTop
        (𝓝 (toWeakSpace ℝ (ℝ × ℝ) (0, 0))) ∧
      Tendsto y_n atTop (𝓝 (0, 0)) ∧
      IsMinOn φ univ ((0, 0), (0, 0)) := by
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → EReal :=
    fun p ↦ ((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 : ℝ) : EReal)
  let Φ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → EReal := fun _ ↦ φ
  let x_n : ℕ → ℝ × ℝ := fun _ ↦ (0, 0)
  let y_n : ℕ → ℝ × ℝ := fun _ ↦ (0, 0)
  have hcont_real :
      Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
    ((((continuous_fst.comp continuous_fst).pow 2).add
      ((continuous_snd.comp continuous_fst).pow 2)).add
      ((continuous_fst.comp continuous_snd).pow 2)).add
      ((continuous_snd.comp continuous_snd).pow 2)
  have hcont : Continuous φ := continuous_coe_real_ereal.comp hcont_real
  have hgamma : TendstoWeakStrongGamma Φ φ := by
    refine ⟨fun p ↦ ⟨fun _ ↦ p, tendsto_const_nhds, ?_⟩, fun x y u v hu hv ↦ ?_⟩
    · exact (limsup_const (f := atTop) (φ p)).le
    · obtain ⟨hu1, hu2⟩ := tendsto_toWeakSpace_prod_iff.mp hu
      have hu_strong : Tendsto u atTop (𝓝 x) :=
        (tendsto_toWeakSpace_real_iff.mp hu1).prodMk_nhds (tendsto_toWeakSpace_real_iff.mp hu2)
      have huv : Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (x, y)) := hu_strong.prodMk_nhds hv
      exact ((hcont.tendsto (x, y)).comp huv).liminf_eq.ge
  have hmin_n : ∀ n, IsMinOn (Φ n) univ (x_n n, y_n n) := fun _ p _ ↦ by
    change φ ((0, 0), (0, 0)) ≤ φ p
    dsimp only [φ]
    rw [EReal.coe_le_coe_iff]
    norm_num
    positivity
  have hx : Tendsto (fun n ↦ toWeakSpace ℝ (ℝ × ℝ) (x_n n)) atTop
      (𝓝 (toWeakSpace ℝ (ℝ × ℝ) (0, 0))) := tendsto_const_nhds
  have hy : Tendsto y_n atTop (𝓝 (0, 0)) := tendsto_const_nhds
  exact ⟨hgamma, hmin_n, hx, hy, hgamma.isMinOn_univ_of_tendsto hmin_n hx hy⟩

end WeakStrongGamma

/-! ### Rockafellians -/

section Rockafellian

/-- A bivariate functional `Φ : X × Y → EReal` is a *Rockafellian* for `φ : X → EReal`, anchored
at `yBar : Y`, if `Φ (x, yBar) = φ x` for all `x : X`. -/
def IsRockafellian {X Y : Type*} (φ : X → EReal) (Φ : X × Y → EReal) (yBar : Y) : Prop :=
  ∀ x : X, Φ (x, yBar) = φ x

/-- Definitional characterization of `IsRockafellian φ Φ yBar`. -/
theorem isRockafellian_def {X Y : Type*} (φ : X → EReal) (Φ : X × Y → EReal) (yBar : Y) :
    IsRockafellian φ Φ yBar ↔ ∀ x : X, Φ (x, yBar) = φ x := Iff.rfl

/-- Simp characterization of `IsRockafellian φ Φ yBar`. -/
@[simp, grind =]
theorem isRockafellian_iff {X Y : Type*} {φ : X → EReal} {Φ : X × Y → EReal} {yBar : Y} :
    IsRockafellian φ Φ yBar ↔ ∀ x : X, Φ (x, yBar) = φ x := Iff.rfl

/-- If `Φ` is a Rockafellian for `φ` anchored at `yBar` that equals `⊤` whenever the perturbation
variable differs from `yBar`, then any minimizer `xStar` of `φ` on `S` yields a minimizer
`(xStar, yBar)` of `Φ` on `S ×ˢ Set.univ`. -/
theorem IsRockafellian.isMinOn_of_eq_top_of_ne {X Y : Type*} {φ : X → EReal} {Φ : X × Y → EReal}
    {yBar : Y} (hR : IsRockafellian φ Φ yBar)
    (htop : ∀ x y, y ≠ yBar → Φ (x, y) = ⊤) {S : Set X} {xStar : X} (hmin : IsMinOn φ S xStar) :
    IsMinOn Φ (S ×ˢ univ) (xStar, yBar) := by
  rintro ⟨x, y⟩ ⟨hx, -⟩
  change Φ (xStar, yBar) ≤ Φ (x, y)
  by_cases hy : y = yBar
  · subst hy
    rw [hR xStar, hR x]
    exact hmin hx
  · rw [htop x y hy]
    exact le_top

end Rockafellian

end Papers.arxiv_2604_00226
