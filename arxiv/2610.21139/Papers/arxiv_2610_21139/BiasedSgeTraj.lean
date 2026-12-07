module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_21139.BiasedSgeParams
public import Papers.arxiv_2610_21139.SgeRecursion

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Biased SGE Trajectories on Product Probability Spaces

Product-space stochastic trajectories for Algorithm 2 of Gupta & Li,
`arXiv:2610.21139v1` (`main_arXiv.tex`), driven by i.i.d. oracle
seeds on `Measure.infinitePi`, together with joint measurability, feasibility, `L²` integrability,
conditional variance bounds, zero-mean martingale identities, and a Fubini bridge for random warm
starts, verified under standard Lean axioms.

## Main declarations

- Single-oracle and mini-batch trajectories with `_def`, `_zero`, `_mem`, and measurability API:
  `sgeSingleX`, `sgeSingleZ`, `sgeSingleXPrev`, `sgeTrajX`, `sgeTrajZ`, `sgeTrajXPrev`,
  `measurable_sgeSingleX_uncurry`, `measurable_sgeSingleZ_uncurry`,
  `measurable_sgeTrajX_uncurry`, `measurable_sgeTrajZ_uncurry`.
- `L²` membership, conditional variance, and martingale orthogonality:
  `integrable_obj_gap_of_memLp`, `memLp_sgeSingle_all`, `memLp_sgeSingleX`, `memLp_sgeSingleZ`,
  `integrable_sgeSingleX_objGap`, `sgeSingle_variance_bound`, `sgeSingle_martingale_zero`,
  `memLp_sgeTrajX`, `memLp_sgeTrajZ`, `integrable_sgeTrajX_objGap`, `sgeTraj_martingale_zero`,
  `sgeTraj_variance_le`.
- Random-warm-start Fubini bridge: `integral_objGap_prod_le_of_pointwise_affine`.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

universe u

section Trajectories

variable {d : ℕ} {Ξ : Type u} (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X) (μ η₀ : ℝ)

/-- Single-oracle stochastic SGE iterate `x_t` driven by i.i.d. seeds `ω : ℕ → Ξ`. -/
noncomputable def sgeSingleX (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  sgeX X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ so.query x (ω s)) x₀ t

/-- Definitional unfolding of `sgeSingleX`. -/
theorem sgeSingleX_def (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) :
    sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω =
      sgeX X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
        (fun s x ↦ so.query x (ω s)) x₀ t := by rfl

/-- Single-oracle stochastic SGE proximal iterate `z_t` driven by i.i.d. seeds `ω : ℕ → Ξ`. -/
noncomputable def sgeSingleZ (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  sgeZ X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ so.query x (ω s)) x₀ t

/-- Definitional unfolding of `sgeSingleZ`. -/
theorem sgeSingleZ_def (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) :
    sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t ω =
      sgeZ X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
        (fun s x ↦ so.query x (ω s)) x₀ t := by rfl

/-- Single-oracle stochastic SGE previous iterate `x_{t-1}` driven by i.i.d. seeds `ω : ℕ → Ξ`. -/
noncomputable def sgeSingleXPrev (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  sgeXPrev X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ so.query x (ω s)) x₀ t

/-- Definitional unfolding of `sgeSingleXPrev`. -/
theorem sgeSingleXPrev_def (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) :
    sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ t ω =
      sgeXPrev X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
        (fun s x ↦ so.query x (ω s)) x₀ t := by rfl

/-- Mini-batch stochastic SGE iterate `x_t` on `Ω = ℕ → (Fin m → Ξ)`. -/
noncomputable def sgeTrajX (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin m → Ξ)) : EuclideanSpace ℝ (Fin d) :=
  sgeSingleX X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω

/-- Definitional unfolding of `sgeTrajX`. -/
theorem sgeTrajX_def (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin m → Ξ)) :
    sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t ω =
      sgeSingleX X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω := by rfl

/-- Mini-batch stochastic SGE proximal iterate `z_t` on `Ω = ℕ → (Fin m → Ξ)`. -/
noncomputable def sgeTrajZ (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin m → Ξ)) : EuclideanSpace ℝ (Fin d) :=
  sgeSingleZ X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω

/-- Definitional unfolding of `sgeTrajZ`. -/
theorem sgeTrajZ_def (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin m → Ξ)) :
    sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ t ω =
      sgeSingleZ X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω := by rfl

/-- Mini-batch stochastic SGE previous iterate `x_{t-1}` on `Ω = ℕ → (Fin m → Ξ)`. -/
noncomputable def sgeTrajXPrev (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin m → Ξ)) : EuclideanSpace ℝ (Fin d) :=
  sgeSingleXPrev X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω

/-- Definitional unfolding of `sgeTrajXPrev`. -/
theorem sgeTrajXPrev_def (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → (Fin m → Ξ)) :
    sgeTrajXPrev X hXne hXclosed hXconv μ η₀ so m x₀ t ω =
      sgeSingleXPrev X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω := by rfl

/-- Initial single-oracle iterate `sgeSingleX ... 0 ω = x₀`. -/
@[simp] theorem sgeSingleX_zero (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Ξ) : sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ 0 ω = x₀ := by
  rw [sgeSingleX_def (so := so), sgeX_zero]

/-- Initial single-oracle proximal iterate `sgeSingleZ ... 0 ω = x₀`. -/
@[simp] theorem sgeSingleZ_zero (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Ξ) : sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ 0 ω = x₀ := by
  rw [sgeSingleZ_def (so := so), sgeZ_zero]

/-- Initial single-oracle previous iterate `sgeSingleXPrev ... 0 ω = x₀`. -/
@[simp] theorem sgeSingleXPrev_zero (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Ξ) : sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ 0 ω = x₀ := by
  rw [sgeSingleXPrev_def (so := so), sgeXPrev_zero]

/-- Previous single-oracle iterate at `t + 1` equals `sgeSingleX ... t`. -/
@[simp] theorem sgeSingleXPrev_succ (so : StochasticOracle d Ξ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) :
    sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ (t + 1) ω =
      sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω := by
  rw [sgeSingleXPrev_def (so := so), sgeSingleX_def (so := so), sgeXPrev_succ]

/-- Initial mini-batch iterate `sgeTrajX ... 0 ω = x₀`. -/
@[simp] theorem sgeTrajX_zero (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → (Fin m → Ξ)) : sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ 0 ω = x₀ := by
  rw [sgeTrajX_def (so := so), sgeSingleX_zero]

/-- Initial mini-batch proximal iterate `sgeTrajZ ... 0 ω = x₀`. -/
@[simp] theorem sgeTrajZ_zero (so : StochasticOracle d Ξ) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → (Fin m → Ξ)) : sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ 0 ω = x₀ := by
  rw [sgeTrajZ_def (so := so), sgeSingleZ_zero]

/-- Feasibility of single-oracle iterates `sgeSingleX ... t ω ∈ X` when `x₀ ∈ X`. -/
theorem sgeSingleX_mem (so : StochasticOracle d Ξ) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (t : ℕ) (ω : ℕ → Ξ) : sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω ∈ X := by
  rw [sgeSingleX_def]
  exact sgeX_mem X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ so.query x (ω s)) x₀ hx₀ t fun _ hj _ ↦ sgeTau_nonneg hj

/-- Feasibility of single-oracle proximal iterates `sgeSingleZ ... t ω ∈ X` when `x₀ ∈ X`. -/
theorem sgeSingleZ_mem (so : StochasticOracle d Ξ) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (t : ℕ) (ω : ℕ → Ξ) : sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t ω ∈ X := by
  rw [sgeSingleZ_def]
  exact sgeZ_mem X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ so.query x (ω s)) x₀ hx₀ t

/-- Feasibility of single-oracle previous iterates `sgeSingleXPrev ... t ω ∈ X` when `x₀ ∈ X`. -/
theorem sgeSingleXPrev_mem (so : StochasticOracle d Ξ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (t : ℕ) (ω : ℕ → Ξ) :
    sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ t ω ∈ X := by
  rw [sgeSingleXPrev_def]
  exact sgeXPrev_mem X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ so.query x (ω s)) x₀ hx₀ t fun _ hj _ ↦ sgeTau_nonneg hj

/-- Feasibility of mini-batch iterates `sgeTrajX ... t ω ∈ X` when `x₀ ∈ X`. -/
theorem sgeTrajX_mem (so : StochasticOracle d Ξ) (m : ℕ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (t : ℕ) (ω : ℕ → (Fin m → Ξ)) :
    sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t ω ∈ X := by
  rw [sgeTrajX_def]
  exact sgeSingleX_mem X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) hx₀ t ω

/-- Feasibility of mini-batch proximal iterates `sgeTrajZ ... t ω ∈ X` when `x₀ ∈ X`. -/
theorem sgeTrajZ_mem (so : StochasticOracle d Ξ) (m : ℕ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (t : ℕ) (ω : ℕ → (Fin m → Ξ)) :
    sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ t ω ∈ X := by
  rw [sgeTrajZ_def]
  exact sgeSingleZ_mem X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) hx₀ t ω

/-- Joint measurability of `sgeSingleX` in `(x₀, ω)`. -/
theorem measurable_sgeSingleX_uncurry [MeasurableSpace Ξ] {so : StochasticOracle d Ξ}
    (hq : Measurable (Function.uncurry so.query)) (t : ℕ) :
    Measurable (Function.uncurry fun x₀ ω ↦
      sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω) := by
  have h : (Function.uncurry fun x₀ ω ↦ sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω) =
      fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Ξ) ↦
        sgeX X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
          (fun s x ↦ so.query x (p.2 s)) p.1 t := by
    ext ⟨x₀, ω⟩; simp [Function.uncurry, sgeSingleX_def]
  rw [h]
  exact measurable_sgeX X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau hq t

/-- Joint measurability of `sgeSingleZ` in `(x₀, ω)`. -/
theorem measurable_sgeSingleZ_uncurry [MeasurableSpace Ξ] {so : StochasticOracle d Ξ}
    (hq : Measurable (Function.uncurry so.query)) (t : ℕ) :
    Measurable (Function.uncurry fun x₀ ω ↦
      sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t ω) := by
  have h : (Function.uncurry fun x₀ ω ↦ sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t ω) =
      fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Ξ) ↦
        sgeZ X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
          (fun s x ↦ so.query x (p.2 s)) p.1 t := by
    ext ⟨x₀, ω⟩; simp [Function.uncurry, sgeSingleZ_def]
  rw [h]
  exact measurable_sgeZ X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau hq t

private lemma measurable_uncurry_minibatchOracle [MeasurableSpace Ξ]
    {so : StochasticOracle d Ξ} (hq : Measurable (Function.uncurry so.query)) (m : ℕ) :
    Measurable (Function.uncurry (minibatchOracle so m).query) := by
  have heq : Function.uncurry (minibatchOracle so m).query =
      fun p : EuclideanSpace ℝ (Fin d) × (Fin m → Ξ) ↦
        (1 / (m : ℝ)) • ∑ i : Fin m, so.query p.1 (p.2 i) := by
    ext ⟨x, ξ⟩; simp [Function.uncurry, minibatchOracle_def]
  rw [heq]
  have hsnd : Measurable (Prod.snd : EuclideanSpace ℝ (Fin d) × (Fin m → Ξ) → Fin m → Ξ) :=
    measurable_snd
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    hq.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp hsnd))).const_smul (1 / (m : ℝ))

/-- Joint measurability of `sgeTrajX` in `(x₀, ω)`. -/
theorem measurable_sgeTrajX_uncurry [MeasurableSpace Ξ] {so : StochasticOracle d Ξ}
    (hq : Measurable (Function.uncurry so.query)) (m t : ℕ) :
    Measurable (Function.uncurry fun x₀ ω ↦
      sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t ω) := by
  have h : (Function.uncurry fun x₀ ω ↦ sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t ω) =
      Function.uncurry fun x₀ ω ↦
        sgeSingleX X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω := by
    ext ⟨x₀, ω⟩; simp [Function.uncurry, sgeTrajX_def]
  rw [h]
  exact measurable_sgeSingleX_uncurry X hXne hXclosed hXconv μ η₀
    (measurable_uncurry_minibatchOracle hq m) t

/-- Joint measurability of `sgeTrajZ` in `(x₀, ω)`. -/
theorem measurable_sgeTrajZ_uncurry [MeasurableSpace Ξ] {so : StochasticOracle d Ξ}
    (hq : Measurable (Function.uncurry so.query)) (m t : ℕ) :
    Measurable (Function.uncurry fun x₀ ω ↦
      sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ t ω) := by
  have h : (Function.uncurry fun x₀ ω ↦ sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ t ω) =
      Function.uncurry fun x₀ ω ↦
        sgeSingleZ X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t ω := by
    ext ⟨x₀, ω⟩; simp [Function.uncurry, sgeTrajZ_def]
  rw [h]
  exact measurable_sgeSingleZ_uncurry X hXne hXclosed hXconv μ η₀
    (measurable_uncurry_minibatchOracle hq m) t

end Trajectories

section SingleOracleStochastic

variable {d : ℕ} {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {so : StochasticOracle d Ξ}

/-- Joint law of the past coordinates `(Set.Iio t).domRestrict ω` and coordinate `ω r` (`t ≤ r`)
under `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
private lemma infinitePi_map_Iio_eval {t r : ℕ} (htr : t ≤ r) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map
        (fun ω : ℕ → Ξ ↦ ((Set.Iio t).domRestrict ω, ω r)) =
      (Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν).prod ν := by
  have hdisj : Disjoint (Set.Iio t) ({r} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr (not_lt.mpr htr)
  have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ ν) hdisj).comp measurable_id (measurable_pi_apply (⟨r, rfl⟩ : ({r} : Set ℕ)))
  have hmap := hind.map_prod_eq_prod_map_map
    (Set.measurable_restrict (Set.Iio t)).aemeasurable (measurable_pi_apply r).aemeasurable
  simpa only [Measure.infinitePi_map_restrict', Measure.infinitePi_map_eval] using hmap

/-- Truncated SGE state depending only on seeds in `Set.Iio t`. -/
private noncomputable def sgeStateIio (μ η₀ : ℝ) (so : StochasticOracle d Ξ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω_lt : ↥(Set.Iio t) → Ξ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  sgeState X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    (fun s x ↦ if h : s < t then so.query x (ω_lt ⟨s, h⟩) else 0) x₀ t

private lemma measurable_sgeStateIio (μ η₀ : ℝ)
    (hq : Measurable (Function.uncurry so.query)) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t) := by
  refine measurable_sgeState_general X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
    measurable_const t fun s hs ↦ ?_
  simp only [hs, dite_true]
  exact hq.comp (measurable_snd.prodMk
    ((measurable_pi_apply (⟨s, hs⟩ : Set.Iio t)).comp measurable_fst))

omit [MeasurableSpace Ξ] in
private lemma sgeStateIio_comp_domRestrict (μ η₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : ℕ → Ξ) :
    sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t ((Set.Iio t).domRestrict ω) =
      sgeState X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
        (fun s x ↦ so.query x (ω s)) x₀ t :=
  sgeState_congr_lt X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau x₀ t fun s hs ↦ by
    ext x; simp [hs, Set.domRestrict]

/-- Integrability of the nonnegative objective gap `f (Y ω) - f xStar` for an `X`-valued `L²`
random vector `Y`. -/
theorem integrable_obj_gap_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hf : IsSmoothStronglyConvex μ L f)
    (hmin : IsMinOn f X xStar) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_mem : ∀ ω, Y ω ∈ X) (hY_lp : MemLp Y 2 P) :
    Integrable (fun ω ↦ f (Y ω) - f xStar) P := by
  have hsq : Integrable (fun ω ↦ ‖Y ω - xStar‖ ^ 2) P :=
    (hY_lp.sub (memLp_const xStar)).integrable_norm_pow (by decide)
  have hdom : Integrable (fun ω ↦
      (1 / 2) * ‖gradient f xStar‖ ^ 2 + ((1 + L) / 2) * ‖Y ω - xStar‖ ^ 2) P :=
    (integrable_const _).add (hsq.const_mul _)
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (Y ω) - f xStar) P :=
    (hf.differentiable.continuous.sub continuous_const).comp_aestronglyMeasurable
      hY_lp.aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (hY_mem ω)))]
  linarith [hf.quad_upper (Y ω) xStar, real_inner_le_norm (gradient f xStar) (Y ω - xStar),
    sq_nonneg (‖gradient f xStar‖ - ‖Y ω - xStar‖)]

private lemma measurable_query_sub_meanGrad_sq {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {Y₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hY₁_meas : Measurable Y₁) :
    Measurable (fun p : Ω₁ × Ξ ↦ ‖so.query (Y₁ p.1) p.2 - so.meanGrad ν (Y₁ p.1)‖ ^ 2) := by
  have hmean_meas : Measurable (so.meanGrad ν) :=
    hso.measurable_uncurry_query.stronglyMeasurable.integral_prod_right.measurable
  have hq_meas : Measurable (fun p : Ω₁ × Ξ ↦ so.query (Y₁ p.1) p.2) :=
    hso.measurable_uncurry_query.comp ((hY₁_meas.comp measurable_fst).prodMk measurable_snd)
  have hm_meas : Measurable (fun p : Ω₁ × Ξ ↦ so.meanGrad ν (Y₁ p.1)) :=
    hmean_meas.comp (hY₁_meas.comp measurable_fst)
  exact (continuous_norm.measurable.comp
    (continuous_sub.measurable.comp (hq_meas.prodMk hm_meas))).pow_const 2

private lemma integrable_cond_var_outer {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {Y₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hY₁_meas : Measurable Y₁) (hY₁_mem : ∀ ω₁, Y₁ ω₁ ∈ X)
    (hgap : Integrable (fun ω₁ ↦ f (Y₁ ω₁) - f xStar) P₁) :
    Integrable (fun ω₁ ↦ ∫ ξ, ‖‖so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)‖ ^ 2‖ ∂ν) P₁ := by
  have hh_meas := measurable_query_sub_meanGrad_sq hso hY₁_meas
  have hdom : Integrable (fun ω₁ ↦ so.stateModulus * (f (Y₁ ω₁) - f xStar) +
      so.residualVarSq) P₁ := (hgap.const_mul _).add (integrable_const _)
  refine hdom.mono' hh_meas.aestronglyMeasurable.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hnorm_eq : (fun ξ ↦ ‖‖so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)‖ ^ 2‖) =
      fun ξ ↦ ‖so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)‖ ^ 2 :=
    funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)
  rw [hnorm_eq]
  exact hso.variance_le (hY₁_mem ω₁)

private lemma integrable_prod_of_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {h : Ω₁ × Ω₂ → ℝ} (hh_meas : Measurable h)
    (hslice : ∀ ω₁, Integrable (fun ω₂ ↦ h (ω₁, ω₂)) P₂)
    (houter : Integrable (fun ω₁ ↦ ∫ ω₂, ‖h (ω₁, ω₂)‖ ∂P₂) P₁) :
    Integrable h (P₁.prod P₂) :=
  (integrable_prod_iff hh_meas.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hslice, houter⟩

private lemma integrable_cond_var_of_prod_measure {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {Y₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hY₁_meas : Measurable Y₁) (hY₁_mem : ∀ ω₁, Y₁ ω₁ ∈ X)
    (hgap : Integrable (fun ω₁ ↦ f (Y₁ ω₁) - f xStar) P₁) :
    Integrable (fun p : Ω₁ × Ξ ↦ ‖so.query (Y₁ p.1) p.2 - so.meanGrad ν (Y₁ p.1)‖ ^ 2)
      (P₁.prod ν) := by
  refine integrable_prod_of_bound ?_ ?_ ?_
  · exact measurable_query_sub_meanGrad_sq hso hY₁_meas
  · intro ω₁
    dsimp only
    exact ((hso.memLp_query (hY₁_mem ω₁)).sub
      (memLp_const (so.meanGrad ν (Y₁ ω₁)))).integrable_norm_pow (by decide)
  · dsimp only
    exact integrable_cond_var_outer hso hY₁_meas hY₁_mem hgap

/-- Abstract product-measure conditional variance bound for `so` evaluated at a first-coordinate
random point `Y₁ : Ω₁ → EuclideanSpace ℝ (Fin d)` paired with an independent fresh seed `ξ ~ ν`. -/
private lemma cond_var_of_prod_measure {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {Y₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hY₁_meas : Measurable Y₁) (hY₁_mem : ∀ ω₁, Y₁ ω₁ ∈ X)
    (hgap : Integrable (fun ω₁ ↦ f (Y₁ ω₁) - f xStar) P₁) :
    Integrable (fun p : Ω₁ × Ξ ↦ ‖so.query (Y₁ p.1) p.2 - so.meanGrad ν (Y₁ p.1)‖ ^ 2)
        (P₁.prod ν) ∧
      ∫ p : Ω₁ × Ξ, ‖so.query (Y₁ p.1) p.2 - so.meanGrad ν (Y₁ p.1)‖ ^ 2 ∂(P₁.prod ν) ≤
        so.stateModulus * (∫ ω₁, (f (Y₁ ω₁) - f xStar) ∂P₁) + so.residualVarSq := by
  have hh_int := integrable_cond_var_of_prod_measure hso hY₁_meas hY₁_mem hgap
  have hdom : Integrable (fun ω₁ ↦ so.stateModulus * (f (Y₁ ω₁) - f xStar) +
      so.residualVarSq) P₁ := (hgap.const_mul _).add (integrable_const _)
  refine ⟨hh_int, ?_⟩
  rw [MeasureTheory.integral_prod _ hh_int]
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hdom
    (Filter.Eventually.of_forall fun ω₁ ↦ hso.variance_le (hY₁_mem ω₁))
  rw [integral_add (hgap.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact hle

/-- Abstract product-measure zero-mean martingale identity for centered oracle noise paired with
any first-coordinate random vector `W₁ : Ω₁ → EuclideanSpace ℝ (Fin d)`. -/
private lemma martingale_of_prod_measure {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {Y₁ W₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hY₁_mem : ∀ ω₁, Y₁ ω₁ ∈ X)
    (hint : Integrable (fun p : Ω₁ × Ξ ↦
      inner ℝ (so.query (Y₁ p.1) p.2 - so.meanGrad ν (Y₁ p.1)) (W₁ p.1)) (P₁.prod ν)) :
    ∫ p : Ω₁ × Ξ, inner ℝ (so.query (Y₁ p.1) p.2 - so.meanGrad ν (Y₁ p.1)) (W₁ p.1)
        ∂(P₁.prod ν) = 0 := by
  rw [MeasureTheory.integral_prod _ hint]
  have hzero : ∀ ω₁, ∫ ξ, inner ℝ (so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)) (W₁ ω₁) ∂ν = 0 :=
    fun ω₁ ↦ by
      have hq_int : Integrable (fun ξ ↦ so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)) ν :=
        (hso.integrable_query (hY₁_mem ω₁)).sub (integrable_const _)
      have hcomm := (innerSL ℝ (W₁ ω₁)).integral_comp_comm hq_int
      have hrw : (fun ξ ↦ inner ℝ (so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)) (W₁ ω₁)) =
          fun ξ ↦ (innerSL ℝ (W₁ ω₁)) (so.query (Y₁ ω₁) ξ - so.meanGrad ν (Y₁ ω₁)) := by
        ext ξ; simp only [innerSL_apply_apply]; exact real_inner_comm _ _
      rw [hrw, hcomm, hso.integral_query_sub_meanGrad (hY₁_mem ω₁), map_zero]
  simp [hzero]

/-- Conditional variance bound and `L²` membership for centered oracle noise evaluated at a
`Set.Iio t`-measurable `X`-valued `L²` random point `Y` with fresh coordinate `ω r` (`t ≤ r`). -/
private lemma single_cond_var_of_factor (hf : IsSmoothStronglyConvex μ L f)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {t r : ℕ} (htr : t ≤ r) {Y_lt : (↥(Set.Iio t) → Ξ) → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y_lt) (hY_mem : ∀ ω_lt, Y_lt ω_lt ∈ X)
    (hY_lp : MemLp (fun ω : ℕ → Ξ ↦ Y_lt ((Set.Iio t).domRestrict ω)) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν)) :
    MemLp (fun ω : ℕ → Ξ ↦ so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω))) 2 (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      Integrable (fun ω : ℕ → Ξ ↦ ‖so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω))‖ ^ 2) (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      ∫ ω, ‖so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω))‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ≤
        so.stateModulus *
          (∫ ω, (f (Y_lt ((Set.Iio t).domRestrict ω)) - f xStar)
            ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) + so.residualVarSq := by
  have hφ_meas : Measurable (fun ω : ℕ → Ξ ↦ ((Set.Iio t).domRestrict ω, ω r)) :=
    (Set.measurable_restrict (Set.Iio t)).prodMk (measurable_pi_apply r)
  have hmap := infinitePi_map_Iio_eval (ν := ν) htr
  have hres : (Measure.infinitePi fun _ : ℕ ↦ ν).map (Set.Iio t).domRestrict =
      Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν :=
    Measure.infinitePi_map_restrict' (μ := fun _ : ℕ ↦ ν) (I := Set.Iio t)
  have hmean_meas : Measurable (so.meanGrad ν) :=
    hso.measurable_uncurry_query.stronglyMeasurable.integral_prod_right.measurable
  have hgap_P : Integrable (fun ω : ℕ → Ξ ↦ f (Y_lt ((Set.Iio t).domRestrict ω)) - f xStar)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    integrable_obj_gap_of_memLp hf hmin (fun _ ↦ hY_mem _) hY_lp
  have hgap_meas_lt : Measurable (fun ω_lt : ↥(Set.Iio t) → Ξ ↦ f (Y_lt ω_lt) - f xStar) :=
    (hf.differentiable.continuous.sub continuous_const).measurable.comp hY_meas
  have hgap_lt : Integrable (fun ω_lt : ↥(Set.Iio t) → Ξ ↦ f (Y_lt ω_lt) - f xStar)
      (Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν) := by
    rw [← hres]
    exact (integrable_map_measure hgap_meas_lt.aestronglyMeasurable
      (Set.measurable_restrict (Set.Iio t)).aemeasurable).mpr hgap_P
  obtain ⟨hh_int, hh_le⟩ := cond_var_of_prod_measure hso hY_meas hY_mem hgap_lt
  have hh_meas : Measurable (fun p : (↥(Set.Iio t) → Ξ) × Ξ ↦
      ‖so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)‖ ^ 2) :=
    (((hso.measurable_uncurry_query.comp ((hY_meas.comp measurable_fst).prodMk measurable_snd)).sub
      (hmean_meas.comp (hY_meas.comp measurable_fst))).norm).pow_const 2
  have hh_sm : AEStronglyMeasurable
      (fun p : (↥(Set.Iio t) → Ξ) × Ξ ↦ ‖so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)‖ ^ 2)
      ((Measure.infinitePi fun _ : ℕ ↦ ν).map
        (fun ω : ℕ → Ξ ↦ ((Set.Iio t).domRestrict ω, ω r))) := by
    rw [hmap]; exact hh_meas.aestronglyMeasurable
  have hh_int_map : Integrable
      (fun p : (↥(Set.Iio t) → Ξ) × Ξ ↦ ‖so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)‖ ^ 2)
      ((Measure.infinitePi fun _ : ℕ ↦ ν).map
        (fun ω : ℕ → Ξ ↦ ((Set.Iio t).domRestrict ω, ω r))) := by
    rw [hmap]; exact hh_int
  have hsq_P : Integrable (fun ω : ℕ → Ξ ↦ ‖so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
      so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω))‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (integrable_map_measure hh_sm hφ_meas.aemeasurable).mp hh_int_map
  have hδ_meas : Measurable (fun ω : ℕ → Ξ ↦ so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
      so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω))) :=
    (hso.measurable_uncurry_query.comp
      ((hY_meas.comp (Set.measurable_restrict (Set.Iio t))).prodMk (measurable_pi_apply r))).sub
      (hmean_meas.comp (hY_meas.comp (Set.measurable_restrict (Set.Iio t))))
  refine ⟨(memLp_two_iff_integrable_sq_norm hδ_meas.aestronglyMeasurable).mpr hsq_P, hsq_P, ?_⟩
  have heq1 : ∫ ω, ‖so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω))‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ p : (↥(Set.Iio t) → Ξ) × Ξ, ‖so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)‖ ^ 2
        ∂((Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν).prod ν) := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hh_sm]
  have heq2 : ∫ ω_lt, (f (Y_lt ω_lt) - f xStar) ∂(Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν) =
      ∫ ω, (f (Y_lt ((Set.Iio t).domRestrict ω)) - f xStar)
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
    rw [← hres, integral_map (Set.measurable_restrict (Set.Iio t)).aemeasurable
      hgap_meas_lt.aestronglyMeasurable]
  rw [heq1, ← heq2]
  exact hh_le

/-- Conditional zero-mean martingale identity for `so.query (Y ω) (ω r) - so.meanGrad ν (Y ω)`
paired with any `Set.Iio t`-measurable `L²` vector `W` (`t ≤ r`). -/
private lemma single_martingale_of_factor (hf : IsSmoothStronglyConvex μ L f)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {t r : ℕ} (htr : t ≤ r)
    {Y_lt W_lt : (↥(Set.Iio t) → Ξ) → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y_lt) (hW_meas : Measurable W_lt)
    (hY_mem : ∀ ω_lt, Y_lt ω_lt ∈ X)
    (hY_lp : MemLp (fun ω : ℕ → Ξ ↦ Y_lt ((Set.Iio t).domRestrict ω)) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν))
    (hW_lp : MemLp (fun ω : ℕ → Ξ ↦ W_lt ((Set.Iio t).domRestrict ω)) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν)) :
    Integrable (fun ω : ℕ → Ξ ↦ inner ℝ (so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω)))
        (W_lt ((Set.Iio t).domRestrict ω))) (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      ∫ ω, inner ℝ (so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω)))
        (W_lt ((Set.Iio t).domRestrict ω)) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 0 := by
  have hφ_meas : Measurable (fun ω : ℕ → Ξ ↦ ((Set.Iio t).domRestrict ω, ω r)) :=
    (Set.measurable_restrict (Set.Iio t)).prodMk (measurable_pi_apply r)
  have hmap := infinitePi_map_Iio_eval (ν := ν) htr
  have hmean_meas : Measurable (so.meanGrad ν) :=
    hso.measurable_uncurry_query.stronglyMeasurable.integral_prod_right.measurable
  have hδ_lp := (single_cond_var_of_factor hf hmin hso htr hY_meas hY_mem hY_lp).1
  have hh_meas : Measurable (fun p : (↥(Set.Iio t) → Ξ) × Ξ ↦
      inner ℝ (so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)) (W_lt p.1)) :=
    continuous_inner.measurable.comp
      (((hso.measurable_uncurry_query.comp
        ((hY_meas.comp measurable_fst).prodMk measurable_snd)).sub
        (hmean_meas.comp (hY_meas.comp measurable_fst))).prodMk (hW_meas.comp measurable_fst))
  have hh_sm : AEStronglyMeasurable
      (fun p : (↥(Set.Iio t) → Ξ) × Ξ ↦
        inner ℝ (so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)) (W_lt p.1))
      ((Measure.infinitePi fun _ : ℕ ↦ ν).map
        (fun ω : ℕ → Ξ ↦ ((Set.Iio t).domRestrict ω, ω r))) := by
    rw [hmap]; exact hh_meas.aestronglyMeasurable
  have hint_P : Integrable (fun ω : ℕ → Ξ ↦
      inner ℝ (so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω)))
        (W_lt ((Set.Iio t).domRestrict ω))) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (hδ_lp.norm.integrable_mul hW_lp.norm).mono' (hh_meas.comp hφ_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hh_int : Integrable
      (fun p : (↥(Set.Iio t) → Ξ) × Ξ ↦
        inner ℝ (so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)) (W_lt p.1))
      ((Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν).prod ν) := by
    rw [← hmap]; exact (integrable_map_measure hh_sm hφ_meas.aemeasurable).mpr hint_P
  refine ⟨hint_P, ?_⟩
  have heq : ∫ ω, inner ℝ (so.query (Y_lt ((Set.Iio t).domRestrict ω)) (ω r) -
        so.meanGrad ν (Y_lt ((Set.Iio t).domRestrict ω)))
        (W_lt ((Set.Iio t).domRestrict ω)) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ p : (↥(Set.Iio t) → Ξ) × Ξ,
        inner ℝ (so.query (Y_lt p.1) p.2 - so.meanGrad ν (Y_lt p.1)) (W_lt p.1)
        ∂((Measure.infinitePi fun _ : ↥(Set.Iio t) ↦ ν).prod ν) := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hh_sm]
  rw [heq]
  exact martingale_of_prod_measure hso hY_mem hh_int

/-- `L²` membership of the mean gradient `ω ↦ so.meanGrad ν (Y ω)` for an `X`-valued `L²` random
point `Y`. -/
private lemma memLp_meanGrad_comp (hf : IsSmoothStronglyConvex μ L f)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ X) (hY_lp : MemLp Y 2 P) :
    MemLp (fun ω ↦ so.meanGrad ν (Y ω)) 2 P := by
  have hmean_meas : Measurable (so.meanGrad ν) :=
    hso.measurable_uncurry_query.stronglyMeasurable.integral_prod_right.measurable
  have hdom : MemLp (fun ω ↦ so.bias + L * ‖Y ω - xStar‖ + ‖gradient f xStar‖) 2 P :=
    ((memLp_const so.bias).add (((hY_lp.sub (memLp_const xStar)).norm).const_mul L)).add
      (memLp_const ‖gradient f xStar‖)
  refine hdom.mono' (hmean_meas.comp hY_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 := hso.norm_meanGrad_sub_gradient_le (hY_mem ω)
  have h2 := hf.hasLipschitzGrad.lipschitz (Y ω) xStar
  have ha := norm_add_le (so.meanGrad ν (Y ω) - gradient f (Y ω))
    ((gradient f (Y ω) - gradient f xStar) + gradient f xStar)
  have hb := norm_add_le (gradient f (Y ω) - gradient f xStar) (gradient f xStar)
  rw [show (so.meanGrad ν (Y ω) - gradient f (Y ω)) +
      ((gradient f (Y ω) - gradient f xStar) + gradient f xStar) = so.meanGrad ν (Y ω) by
    abel] at ha
  linarith

private lemma memLp_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ u ω + v ω) 2 P := hu.add hv

private lemma memLp_sub_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ u ω - v ω) 2 P := hu.sub hv

private lemma memLp_const_smul_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : MemLp u 2 P) :
    MemLp (fun ω ↦ c • u ω) 2 P := hu.const_smul c

private lemma memLp_euclidProj_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hxStar : xStar ∈ X)
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P)
    (hproj_meas : Measurable (fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω))) :
    MemLp (fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω)) 2 P := by
  have hsub_meas : Measurable (fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω) - xStar) :=
    continuous_sub.measurable.comp (hproj_meas.prodMk measurable_const)
  have hproj_sub : MemLp (fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω) - xStar) 2 P := by
    refine (memLp_sub_fun hu (memLp_const xStar)).mono hsub_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    conv_lhs => rw [← euclidProj_eq_self hXne hXclosed hXconv hxStar]
    exact norm_euclidProj_sub_le hXne hXclosed hXconv (u ω) xStar
  rw [show (fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω)) =
      fun ω ↦ (euclidProj X hXne hXclosed hXconv (u ω) - xStar) + xStar from
    funext fun ω ↦ by rw [sub_add_cancel]]
  exact memLp_add_fun hproj_sub (memLp_const xStar)

private lemma sgeStateIio_spec (μ η₀ : ℝ) (hq : Measurable (Function.uncurry so.query))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    let S := sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t
    Measurable (fun ω_lt ↦ (S ω_lt).1) ∧ Measurable (fun ω_lt ↦ (S ω_lt).2.1) ∧
      Measurable (fun ω_lt ↦ (S ω_lt).2.2) ∧
      (∀ ω_lt, (S ω_lt).1 ∈ X) ∧ (∀ ω_lt, (S ω_lt).2.1 ∈ X) ∧
      (sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ t =
        fun ω ↦ (S ((Set.Iio t).domRestrict ω)).1) ∧
      (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t =
        fun ω ↦ (S ((Set.Iio t).domRestrict ω)).2.1) ∧
      (sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t =
        fun ω ↦ (S ((Set.Iio t).domRestrict ω)).2.2) := by
  have hst := measurable_sgeStateIio hXne hXclosed hXconv μ η₀ hq x₀ t
  refine ⟨measurable_fst.comp hst, measurable_fst.comp (measurable_snd.comp hst),
    measurable_snd.comp (measurable_snd.comp hst),
    fun _ ↦ sgeXPrev_mem X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau _ x₀ hx₀ t
      fun _ hj _ ↦ sgeTau_nonneg hj,
    fun _ ↦ sgeX_mem X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau _ x₀ hx₀ t
      fun _ hj _ ↦ sgeTau_nonneg hj,
    funext fun ω ↦ by
      rw [sgeSingleXPrev_def, sgeStateIio_comp_domRestrict hXne hXclosed hXconv μ η₀ x₀ t ω]; rfl,
    funext fun ω ↦ by
      rw [sgeSingleX_def, sgeStateIio_comp_domRestrict hXne hXclosed hXconv μ η₀ x₀ t ω]; rfl,
    funext fun ω ↦ by
      rw [sgeSingleZ_def, sgeStateIio_comp_domRestrict hXne hXclosed hXconv μ η₀ x₀ t ω]; rfl⟩

/-- One-step `L²` propagation for `(sgeSingleXPrev, sgeSingleX, sgeSingleZ)`. -/
private lemma memLp_sgeSingle_succ (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ)
    (hxp_lp : MemLp (sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν))
    (hxc_lp : MemLp (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν))
    (hzc_lp : MemLp (sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν)) :
    MemLp (sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ (t + 1)) 2
        (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      MemLp (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ (t + 1)) 2
        (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      MemLp (sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ (t + 1)) 2
        (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ ν
  let xSeq := sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀
  let xpSeq := sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀
  let zSeq := sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀
  obtain ⟨hxp_m, hxc_m, _, hxp_mem, hxc_mem, hxp_eq, hxc_eq, _⟩ :=
    sgeStateIio_spec hXne hXclosed hXconv μ η₀ hso.measurable_uncurry_query hx₀ t
  have hδxc_lp := (single_cond_var_of_factor hf hmin hso le_rfl hxc_m hxc_mem
    (hxc_eq ▸ hxc_lp)).1
  have hδxp_lp := (single_cond_var_of_factor hf hmin hso le_rfl hxp_m hxp_mem
    (hxp_eq ▸ hxp_lp)).1
  have hmg_xc := memLp_meanGrad_comp hf hso
    (hxc_m.comp (Set.measurable_restrict (Set.Iio t))) (fun _ ↦ hxc_mem _) (hxc_eq ▸ hxc_lp)
  have hmg_xp := memLp_meanGrad_comp hf hso
    (hxp_m.comp (Set.measurable_restrict (Set.Iio t))) (fun _ ↦ hxp_mem _) (hxp_eq ▸ hxp_lp)
  have hgxc_lp : MemLp (fun ω : ℕ → Ξ ↦ so.query (xSeq t ω) (ω t)) 2 P :=
    (memLp_add_fun hδxc_lp hmg_xc).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [xSeq]; simp only [Function.comp_apply, sub_add_cancel, hxc_eq])
  have hgxp_lp : MemLp (fun ω : ℕ → Ξ ↦ so.query (xpSeq t ω) (ω t)) 2 P :=
    (memLp_add_fun hδxp_lp hmg_xp).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [xpSeq]; simp only [Function.comp_apply, sub_add_cancel, hxp_eq])
  have hgT_lp : MemLp (fun ω : ℕ → Ξ ↦
      sgeTildeG X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
        (fun s x ↦ so.query x (ω s)) x₀ (t + 1)) 2 P :=
    (memLp_add_fun hgxc_lp
      (memLp_const_smul_fun (sgeAlpha (t + 1)) (memLp_sub_fun hgxc_lp hgxp_lp))).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [xSeq, xpSeq]; rw [sgeTildeG_succ, sgeSingleX_def, sgeSingleXPrev_def])
  let u : (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (1 / (μ * sgeAlpha (t + 1) + sgeEta μ η₀ (t + 1))) •
      ((μ * sgeAlpha (t + 1)) • xSeq t ω + sgeEta μ η₀ (t + 1) • zSeq t ω -
        sgeTildeG X hXne hXclosed hXconv μ sgeAlpha (sgeEta μ η₀) sgeTau
          (fun s x ↦ so.query x (ω s)) x₀ (t + 1))
  have hu_lp : MemLp u 2 P :=
    memLp_const_smul_fun _ (memLp_sub_fun (memLp_add_fun
      (memLp_const_smul_fun _ hxc_lp) (memLp_const_smul_fun _ hzc_lp)) hgT_lp)
  have hz_eq : zSeq (t + 1) = fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω) := funext fun ω ↦ by
    dsimp only [zSeq, xSeq, u]; rw [sgeSingleZ_def, sgeZ_succ, proxQuadStep_def,
      sgeSingleX_def, sgeSingleZ_def]
  have hz_meas : Measurable (fun ω ↦ euclidProj X hXne hXclosed hXconv (u ω)) := by
    rw [← hz_eq]
    have hcomp : zSeq (t + 1) =
        (Function.uncurry fun y ω ↦ sgeSingleZ X hXne hXclosed hXconv μ η₀ so y (t + 1) ω) ∘
          fun ω ↦ (x₀, ω) := funext fun _ ↦ rfl
    rw [hcomp]
    exact (measurable_sgeSingleZ_uncurry X hXne hXclosed hXconv μ η₀
      hso.measurable_uncurry_query (t + 1)).comp
      ((measurable_const (a := x₀)).prodMk measurable_id)
  have hz_lp : MemLp (zSeq (t + 1)) 2 P := by
    rw [hz_eq]; exact memLp_euclidProj_comp hXne hXclosed hXconv hxStar hu_lp hz_meas
  have hx_lp : MemLp (xSeq (t + 1)) 2 P :=
    (memLp_const_smul_fun (1 / (1 + sgeTau (t + 1)))
      (memLp_add_fun hz_lp (memLp_const_smul_fun (sgeTau (t + 1)) hxc_lp))).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [xSeq, zSeq]; simp only [sgeSingleX_def, sgeSingleZ_def, sgeX_succ])
  have hxp_next : MemLp (xpSeq (t + 1)) 2 P :=
    hxc_lp.ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [xSeq, xpSeq]; rw [sgeSingleXPrev_succ])
  exact ⟨hxp_next, hx_lp, hz_lp⟩

/-- Joint `L²(P)` membership of `(sgeSingleXPrev, sgeSingleX, sgeSingleZ)` at every step `t : ℕ`
under `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem memLp_sgeSingle_all (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) :
    ∀ t : ℕ,
      MemLp (sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ t) 2
          (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
        MemLp (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t) 2
          (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
        MemLp (sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t) 2
          (Measure.infinitePi fun _ : ℕ ↦ ν)
  | 0 => by
      rw [show sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀ 0 = fun _ ↦ x₀ from
          funext (sgeSingleXPrev_zero X hXne hXclosed hXconv μ η₀ so x₀),
        show sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ 0 = fun _ ↦ x₀ from
          funext (sgeSingleX_zero X hXne hXclosed hXconv μ η₀ so x₀),
        show sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ 0 = fun _ ↦ x₀ from
          funext (sgeSingleZ_zero X hXne hXclosed hXconv μ η₀ so x₀)]
      exact ⟨memLp_const x₀, memLp_const x₀, memLp_const x₀⟩
  | t + 1 => by
      obtain ⟨hxp, hxc, hzc⟩ := memLp_sgeSingle_all hf hxStar hmin hso (η₀ := η₀) hx₀ t
      exact memLp_sgeSingle_succ hXne hXclosed hXconv hf hxStar hmin hso hx₀ t hxp hxc hzc

/-- `L²` membership of `sgeSingleX` at every step `t : ℕ`. -/
theorem memLp_sgeSingleX (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    MemLp (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (memLp_sgeSingle_all hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).2.1

/-- `L²` membership of `sgeSingleZ` at every step `t : ℕ`. -/
theorem memLp_sgeSingleZ (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    MemLp (sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (memLp_sgeSingle_all hXne hXclosed hXconv hf hxStar hmin hso hx₀ t).2.2

/-- Integrability of the single-oracle objective gap `f (sgeSingleX ... t ω) - f xStar`. -/
theorem integrable_sgeSingleX_objGap (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    Integrable (fun ω ↦ f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω) - f xStar)
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  integrable_obj_gap_of_memLp hf hmin
    (sgeSingleX_mem X hXne hXclosed hXconv μ η₀ so hx₀ t)
    (memLp_sgeSingleX hXne hXclosed hXconv hf hxStar hmin hso hx₀ t)

/-- Single-oracle conditional variance bound at step `t` with seed `ω r` (`t ≤ r`). -/
theorem sgeSingle_variance_bound (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {t r : ℕ} (htr : t ≤ r) :
    Integrable (fun ω : ℕ → Ξ ↦
        ‖so.query (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω) (ω r) -
          so.meanGrad ν (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω)‖ ^ 2)
        (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      ∫ ω, ‖so.query (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω) (ω r) -
          so.meanGrad ν (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ≤
        so.stateModulus *
          (∫ ω, (f (sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω) - f xStar)
            ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) + so.residualVarSq := by
  have hlp := memLp_sgeSingleX hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ t
  obtain ⟨_, hxc_m, _, _, hxc_mem, _, hxc_eq, _⟩ :=
    sgeStateIio_spec hXne hXclosed hXconv μ η₀ hso.measurable_uncurry_query hx₀ t
  have hres := single_cond_var_of_factor hf hmin hso htr hxc_m hxc_mem (hxc_eq ▸ hlp)
  have hpt : ∀ ω, (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t ((Set.Iio t).domRestrict ω)).2.1 =
      sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀ t ω := fun ω ↦ (congrFun hxc_eq ω).symm
  simp_rw [hpt] at hres
  exact ⟨hres.2.1, hres.2.2⟩

/-- Single-oracle conditional zero-mean martingale identity at step `t`. -/
theorem sgeSingle_martingale_zero (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hso : IsMixedFidelityOracle ν X f (f xStar) so) {η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let xSeq := sgeSingleX X hXne hXclosed hXconv μ η₀ so x₀
    let xpSeq := sgeSingleXPrev X hXne hXclosed hXconv μ η₀ so x₀
    let zSeq := sgeSingleZ X hXne hXclosed hXconv μ η₀ so x₀
    let δ := fun r u ω ↦ so.query u (ω r) - so.meanGrad ν u
    Integrable (fun ω ↦ inner ℝ (sgeAlpha (t + 1) • δ t (xpSeq t ω) ω -
        (1 + sgeAlpha (t + 1)) • δ t (xSeq t ω) ω) (zSeq t ω - xStar)) P ∧
      ∫ ω, inner ℝ (sgeAlpha (t + 1) • δ t (xpSeq t ω) ω -
        (1 + sgeAlpha (t + 1)) • δ t (xSeq t ω) ω) (zSeq t ω - xStar) ∂P = 0 := by
  intro P xSeq xpSeq zSeq δ
  obtain ⟨hxp_lp, hxc_lp, hzc_lp⟩ :=
    memLp_sgeSingle_all hXne hXclosed hXconv hf hxStar hmin hso (η₀ := η₀) hx₀ t
  obtain ⟨hxp_m, hxc_m, hzc_m, hxp_mem, hxc_mem, hxp_eq, hxc_eq, hzc_eq0⟩ :=
    sgeStateIio_spec hXne hXclosed hXconv μ η₀ hso.measurable_uncurry_query hx₀ t
  have hzc_eq : (fun ω ↦ zSeq t ω - xStar) =
      fun ω ↦ (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t ((Set.Iio t).domRestrict ω)).2.2 -
        xStar := funext fun ω ↦ by dsimp only [zSeq]; rw [congrFun hzc_eq0 ω]
  have hzc_sub_m : Measurable fun ω_lt ↦
      (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t ω_lt).2.2 - xStar :=
    continuous_sub.measurable.comp (hzc_m.prodMk measurable_const)
  have hzc_sub_lp : MemLp (fun ω ↦
      (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t ((Set.Iio t).domRestrict ω)).2.2 -
        xStar) 2 P := hzc_eq ▸ memLp_sub_fun hzc_lp (memLp_const xStar)
  have hm_xp := single_martingale_of_factor hf hmin hso le_rfl hxp_m hzc_sub_m
    hxp_mem (hxp_eq ▸ hxp_lp) hzc_sub_lp
  have hm_xc := single_martingale_of_factor hf hmin hso le_rfl hxc_m hzc_sub_m
    hxc_mem (hxc_eq ▸ hxc_lp) hzc_sub_lp
  have hrew_p : ∀ ω, (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t
      ((Set.Iio t).domRestrict ω)).1 = xpSeq t ω := fun ω ↦ (congrFun hxp_eq ω).symm
  have hrew_x : ∀ ω, (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t
      ((Set.Iio t).domRestrict ω)).2.1 = xSeq t ω := fun ω ↦ (congrFun hxc_eq ω).symm
  have hrew_z : ∀ ω, (sgeStateIio hXne hXclosed hXconv μ η₀ so x₀ t
      ((Set.Iio t).domRestrict ω)).2.2 - xStar = zSeq t ω - xStar :=
    fun ω ↦ (congrFun hzc_eq ω).symm
  simp_rw [hrew_p, hrew_z] at hm_xp
  simp_rw [hrew_x, hrew_z] at hm_xc
  have hpt : (fun ω ↦ inner ℝ (sgeAlpha (t + 1) • δ t (xpSeq t ω) ω -
      (1 + sgeAlpha (t + 1)) • δ t (xSeq t ω) ω) (zSeq t ω - xStar)) =
      fun ω ↦ sgeAlpha (t + 1) * inner ℝ (δ t (xpSeq t ω) ω) (zSeq t ω - xStar) -
        (1 + sgeAlpha (t + 1)) * inner ℝ (δ t (xSeq t ω) ω) (zSeq t ω - xStar) := by
    ext ω; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [hpt]
  refine ⟨(hm_xp.1.const_mul _).sub (hm_xc.1.const_mul _), ?_⟩
  rw [integral_sub (hm_xp.1.const_mul _) (hm_xc.1.const_mul _), integral_const_mul,
    integral_const_mul, hm_xp.2, hm_xc.2]; ring

end SingleOracleStochastic

section MinibatchTrajAPI

variable {d : ℕ} {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {so : StochasticOracle d Ξ}

/-- `L²` membership of the mini-batch SGE iterate `sgeTrajX` at every step `t : ℕ`. -/
theorem memLp_sgeTrajX (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {m : ℕ} (hm : 0 < m) {η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    MemLp (sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν) := by
  have heq : sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t =
      sgeSingleX X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t :=
    funext (sgeTrajX_def X hXne hXclosed hXconv μ η₀ so m x₀ t)
  rw [heq]
  exact memLp_sgeSingleX hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) hx₀ t

/-- `L²` membership of the mini-batch SGE proximal iterate `sgeTrajZ` at every step `t : ℕ`. -/
theorem memLp_sgeTrajZ (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {m : ℕ} (hm : 0 < m) {η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    MemLp (sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ t) 2
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν) := by
  have heq : sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀ t =
      sgeSingleZ X hXne hXclosed hXconv μ η₀ (minibatchOracle so m) x₀ t :=
    funext (sgeTrajZ_def X hXne hXclosed hXconv μ η₀ so m x₀ t)
  rw [heq]
  exact memLp_sgeSingleZ hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) hx₀ t

/-- Integrability of the objective gap `f (sgeTrajX ... t ω) - f xStar`. -/
theorem integrable_sgeTrajX_objGap (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {m : ℕ} (hm : 0 < m) {η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    Integrable (fun ω ↦ f (sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀ t ω) - f xStar)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν) :=
  integrable_obj_gap_of_memLp hf hmin
    (sgeTrajX_mem X hXne hXclosed hXconv μ η₀ so m hx₀ t)
    (memLp_sgeTrajX hXne hXclosed hXconv hf hxStar hmin hso hm hx₀ t)

/-- Conditional zero-mean martingale identity for mini-batch SGE at step `t`. -/
theorem sgeTraj_martingale_zero (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {m : ℕ} (hm : 0 < m) {η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (t : ℕ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    let xSeq := sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀
    let xpSeq := sgeTrajXPrev X hXne hXclosed hXconv μ η₀ so m x₀
    let zSeq := sgeTrajZ X hXne hXclosed hXconv μ η₀ so m x₀
    let δ := fun r u ω ↦ (minibatchOracle so m).query u (ω r) -
      (minibatchOracle so m).meanGrad (Measure.pi fun _ : Fin m ↦ ν) u
    ∫ ω, inner ℝ (sgeAlpha (t + 1) • δ t (xpSeq t ω) ω -
        (1 + sgeAlpha (t + 1)) • δ t (xSeq t ω) ω) (zSeq t ω - xStar) ∂P = 0 := by
  have h := (sgeSingle_martingale_zero hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) (η₀ := η₀) hx₀ t).2
  simpa only [sgeTrajX_def, sgeTrajXPrev_def, sgeTrajZ_def] using h

/-- Conditional variance bound for mini-batch SGE at step `t` with seed `ω r` (`t ≤ r`). -/
theorem sgeTraj_variance_le (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hso : IsMixedFidelityOracle ν X f (f xStar) so)
    {m : ℕ} (hm : 0 < m) {η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {t r : ℕ} (htr : t ≤ r) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin m ↦ ν
    let xSeq := sgeTrajX X hXne hXclosed hXconv μ η₀ so m x₀
    let δ := fun s u ω ↦ (minibatchOracle so m).query u (ω s) -
      (minibatchOracle so m).meanGrad (Measure.pi fun _ : Fin m ↦ ν) u
    ∫ ω, ‖δ r (xSeq t ω) ω‖ ^ 2 ∂P ≤
      (so.stateModulus / (m : ℝ)) * (∫ ω, (f (xSeq t ω) - f xStar) ∂P) +
        so.residualVarSq / (m : ℝ) := by
  have h := (sgeSingle_variance_bound hXne hXclosed hXconv hf hxStar hmin
    (isMixedFidelityOracle_minibatchOracle ν hso hm) (η₀ := η₀) hx₀ htr).2
  simpa only [sgeTrajX_def, minibatchOracle_def] using h

/-- Fubini/Tonelli bridge for random warm starts: lifts a pointwise affine objective-gap bound
`∫ ω, (f (K x₀ ω) - f xStar) ∂νs ≤ a ‖x₀ - xStar‖² + b (f x₀ - f xStar) + c` on `X` to an
independent `X`-valued `L²` random initialization `Y : Ω₀ → EuclideanSpace ℝ (Fin d)`. -/
theorem integral_objGap_prod_le_of_pointwise_affine {Ω₀ Ωs : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ωs] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {νs : Measure Ωs} [IsProbabilityMeasure νs]
    (hf : IsSmoothStronglyConvex μ L f) (hmin : IsMinOn f X xStar)
    {K : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hK_meas : Measurable (Function.uncurry K)) (hK_mem : ∀ x₀ ∈ X, ∀ ω, K x₀ ω ∈ X)
    {a b c : ℝ}
    (hpt : ∀ x₀ ∈ X, Integrable (fun ω ↦ f (K x₀ ω) - f xStar) νs ∧
      ∫ ω, (f (K x₀ ω) - f xStar) ∂νs ≤ a * ‖x₀ - xStar‖ ^ 2 + b * (f x₀ - f xStar) + c)
    {Y : Ω₀ → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_mem : ∀ ω₀, Y ω₀ ∈ X) (hY_lp : MemLp Y 2 P₀) :
    Integrable (fun p : Ω₀ × Ωs ↦ f (K (Y p.1) p.2) - f xStar) (P₀.prod νs) ∧
      ∫ p : Ω₀ × Ωs, (f (K (Y p.1) p.2) - f xStar) ∂(P₀.prod νs) ≤
        a * (∫ ω₀, ‖Y ω₀ - xStar‖ ^ 2 ∂P₀) +
          b * (∫ ω₀, (f (Y ω₀) - f xStar) ∂P₀) + c := by
  let g : Ω₀ × Ωs → ℝ := fun p ↦ f (K (Y p.1) p.2) - f xStar
  have hg_meas : Measurable g :=
    (hf.differentiable.continuous.sub continuous_const).measurable.comp
      (hK_meas.comp ((hY_meas.comp measurable_fst).prodMk measurable_snd))
  have hY_sq : Integrable (fun ω₀ ↦ ‖Y ω₀ - xStar‖ ^ 2) P₀ :=
    (hY_lp.sub (memLp_const xStar)).integrable_norm_pow (by decide)
  have hY_gap : Integrable (fun ω₀ ↦ f (Y ω₀) - f xStar) P₀ :=
    integrable_obj_gap_of_memLp hf hmin hY_mem hY_lp
  have h12 : Integrable (fun ω₀ ↦ a * ‖Y ω₀ - xStar‖ ^ 2 + b * (f (Y ω₀) - f xStar)) P₀ :=
    (hY_sq.const_mul a).add (hY_gap.const_mul b)
  have hdom : Integrable (fun ω₀ ↦ a * ‖Y ω₀ - xStar‖ ^ 2 + b * (f (Y ω₀) - f xStar) + c) P₀ :=
    h12.add (integrable_const c)
  have hg_int : Integrable g (P₀.prod νs) :=
    (integrable_prod_iff hg_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun ω₀ ↦ (hpt (Y ω₀) (hY_mem ω₀)).1,
        hdom.mono' hg_meas.aestronglyMeasurable.norm.integral_prod_right'
          (Filter.Eventually.of_forall fun ω₀ ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
              show (fun ω₂ ↦ ‖g (ω₀, ω₂)‖) = fun ω₂ ↦ g (ω₀, ω₂) from
                funext fun ω₂ ↦
                  Real.norm_of_nonneg (sub_nonneg.mpr (hmin (hK_mem (Y ω₀) (hY_mem ω₀) ω₂)))]
            exact (hpt (Y ω₀) (hY_mem ω₀)).2)⟩
  refine ⟨hg_int, ?_⟩
  rw [MeasureTheory.integral_prod g hg_int]
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω₀ ↦ integral_nonneg fun ω₂ ↦
      sub_nonneg.mpr (hmin (hK_mem (Y ω₀) (hY_mem ω₀) ω₂))) hdom
    (Filter.Eventually.of_forall fun ω₀ ↦ (hpt (Y ω₀) (hY_mem ω₀)).2)
  rw [integral_add h12 (integrable_const c),
    integral_add (hY_sq.const_mul a) (hY_gap.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hle
  exact hle

end MinibatchTrajAPI

end Papers.arxiv_2610_21139
