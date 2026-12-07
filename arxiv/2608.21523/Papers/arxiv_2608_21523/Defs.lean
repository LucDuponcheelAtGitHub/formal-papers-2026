module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas R. Harvey, "What Neural Network
   Field Theory Can and Cannot Realise on a Computer", arXiv:2608.21523 (v2),
   https://arxiv.org/abs/2608.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Neural Network Field Theory Obstructions

This module defines the basic mathematical objects studied in Thomas R. Harvey,
*What Neural Network Field Theory Can and Cannot Realise on a Computer* (`arXiv:2608.21523v2`,
Sections 2–4):

* Pointwise random-field ensembles (`IsPointwiseEnsemble`) on Euclidean space
  `EuclideanSpace ℝ (Fin d)` and their two-point correlation function (`twoPointFn`).
* Euclidean invariance (`IsEuclideanInvariantTwoPoint`), spatial hyperplane reflection
  (`hyperplaneReflect`), two-point reflection positivity (`IsTwoPointReflectionPositive`),
  and the Osterwalder–Schrader reflection-positivity defect (`reflectionPositivityDefect`).
* Spatially smeared two-point functions (`smearedTwoPointFn`).
* The finite-width random cosine network (`cosineNetworkFeature`, `cosineNetworkField`,
  `cosineNetworkMeasure`) and finitely-many-masses completely monotone kernels
  (`completelyMonotoneFiniteMassKernel`).

## Main declarations

* `Papers.arxiv_2608_21523.IsPointwiseEnsemble`: condition `(R1)` that `f · x ∈ L²(μ)` for
  every spatial point `x`.
* `Papers.arxiv_2608_21523.twoPointFn`: the two-point correlation function
  `S₂(x, y) = ∫ ω, f ω x * f ω y ∂μ`.
* `Papers.arxiv_2608_21523.IsEuclideanInvariantTwoPoint`: Euclidean invariance `(R2)` of `S₂`.
* `Papers.arxiv_2608_21523.hyperplaneReflect`: reflection `(x₀, x_⊥) ↦ (-x₀, x_⊥)` across the
  hyperplane `{x | x 0 = 0}`.
* `Papers.arxiv_2608_21523.IsTwoPointReflectionPositive`: two-point reflection positivity `(R4)`.
* `Papers.arxiv_2608_21523.reflectionPositivityDefect`: the quantitative reflection-positivity
  defect `δ = max(0, -λ_min(A))` of a real symmetric form.
* `Papers.arxiv_2608_21523.cosineNetworkMeasure` and
  `Papers.arxiv_2608_21523.cosineNetworkField`: the width-`N` random cosine network ensemble.
* `Papers.arxiv_2608_21523.completelyMonotoneFiniteMassKernel`: finite positive linear
  combination of decaying exponentials `∑ q, α q * exp (-m q * |t|)`.

## Source correspondence

* Section 2 (`\label{sec:obs}`), Equations `(2.2)`–`(2.5)` (`\label{eq:finitevar}`,
  `\label{eq:osform}`, `\label{eq:defect}`, `\label{eq:rp2}`), and Theorem 2.1 (`\label{thm:main}`).
* Section 4 (`\label{sec:d=1}`), Equation `(4.4)` (`\label{eq:cosnet}`), and Theorem 4.1
  (`\label{thm:atomic}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_21523

section EuclideanEnsemble

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Condition `(R1)`: a probability measure `μ` and scalar field `f` on `ℝᵈ` form a *pointwise
ensemble* if `f · x ∈ L²(μ)` for every `x : EuclideanSpace ℝ (Fin d)`. -/
def IsPointwiseEnsemble (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), MemLp (fun ω => f ω x) 2 μ

/-- The two-point correlation function `S₂(x, y) = 𝔼_μ[f(x) f(y)]`. -/
def twoPointFn (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, f ω x * f ω y ∂μ

/-- Unfolding lemma for `twoPointFn`. -/
theorem twoPointFn_def (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoPointFn μ f x y = ∫ ω, f ω x * f ω y ∂μ := rfl

/-- Symmetry of the real two-point function `S₂(x, y) = S₂(y, x)`. -/
theorem twoPointFn_symm (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    twoPointFn μ f x y = twoPointFn μ f y x := by
  simp only [twoPointFn_def, mul_comm]

/-- Non-negativity of the coincident two-point function `S₂(x, x) ≥ 0`. -/
theorem twoPointFn_self_nonneg (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ twoPointFn μ f x x := by
  rw [twoPointFn_def]
  exact integral_nonneg fun ω => mul_self_nonneg (f ω x)

/-- Product integrability of field evaluations at two points in a pointwise ensemble. -/
theorem IsPointwiseEnsemble.integrable_mul {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPointwiseEnsemble μ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => f ω x * f ω y) μ :=
  (hf x).integrable_mul (hf y)

/-- Condition `(R2)`: Euclidean invariance `S₂(g x, g y) = S₂(x, y)` for every rigid motion
`g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)`. -/
def IsEuclideanInvariantTwoPoint (μ : Measure Ω)
    (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)),
    twoPointFn μ f (g x) (g y) = twoPointFn μ f x y

/-- Reflection `Θ(x₀, x_⊥) = (-x₀, x_⊥)` across the hyperplane `{x | x 0 = 0}` in `ℝᵈ`.
When `d = 0`, this is the identity map on the zero-dimensional Euclidean space. -/
def hyperplaneReflect (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  match d with
  | 0 => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0))
  | m + 1 =>
    { toFun := fun x => WithLp.toLp 2 (Function.update x.ofLp 0 (-x.ofLp 0))
      invFun := fun x => WithLp.toLp 2 (Function.update x.ofLp 0 (-x.ofLp 0))
      left_inv := fun x => by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      right_inv := fun x => by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      map_add' := fun x y => by
        ext i
        by_cases hi : i = 0
        · subst hi; simp; ring
        · simp [hi]
      map_smul' := fun r x => by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      norm_map' := fun x => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi] }

/-- Evaluation of `hyperplaneReflect (m + 1)` at coordinate `0` negates the `0`-th coordinate. -/
@[simp]
theorem hyperplaneReflect_succ_apply_zero {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hyperplaneReflect (m + 1) x 0 = -x 0 := by
  simp [hyperplaneReflect]

/-- Evaluation of `hyperplaneReflect (m + 1)` at any coordinate `i ≠ 0` preserves `x i`. -/
@[simp]
theorem hyperplaneReflect_succ_apply_of_ne_zero {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ≠ 0) :
    hyperplaneReflect (m + 1) x i = x i := by
  simp [hyperplaneReflect, hi]

/-- `hyperplaneReflect d` is an involution. -/
@[simp]
theorem hyperplaneReflect_self (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneReflect d (hyperplaneReflect d x) = x := by
  cases d with
  | zero => rfl
  | succ m =>
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]

/-- Condition `(R4)`: two-point reflection positivity across the hyperplane `{x | x 0 = 0}`,
requiring `∑_{a, b} conj(c a) * c b * S₂(Θ x_a, x_b) ≥ 0` for all finite collections of points
`x_a` in the positive half-space `{x | 0 < x 0}` and all complex coefficients `c_a`. -/
def IsTwoPointReflectionPositive {m : ℕ} (μ : Measure Ω)
    (f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℂ) (x : Fin n → EuclideanSpace ℝ (Fin (m + 1))),
    (∀ a, 0 < x a 0) →
    0 ≤ (∑ a, ∑ b, conj (c a) * c b *
      (twoPointFn μ f (hyperplaneReflect (m + 1) (x a)) (x b) : ℂ)).re

end EuclideanEnsemble

section Defect

/-- The Rayleigh quotient `⟨v, A v⟩ / ‖v‖²` of a real matrix `A : Matrix (Fin n) (Fin n) ℝ` at a
vector `v : Fin n → ℝ`. -/
def rayleighQuotient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, v i * A i j * v j) / (∑ i, v i ^ 2)

/-- The minimum Rayleigh quotient `λ_min(A)` of a real `n × n` matrix on nonzero vectors,
defined as `sInf` of `rayleighQuotient A v` over `v ≠ 0` (and `0` when `n = 0`). -/
def minRayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if n = 0 then 0 else sInf {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ rayleighQuotient A v = r}

/-- The reflection-positivity defect `δ(A) = max(0, -λ_min(A))` of an Osterwalder–Schrader
Gram matrix `A`. -/
def reflectionPositivityDefect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max 0 (-minRayleigh A)

/-- The reflection-positivity defect is always nonnegative. -/
theorem reflectionPositivityDefect_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ reflectionPositivityDefect A :=
  le_max_left 0 _

/-- If a nonzero vector `v` gives a strictly negative quadratic form `vᵀ A v < 0`, then the
reflection-positivity defect is strictly positive and bounded below by `-vᵀ A v / ‖v‖₂²`. -/
theorem neg_rayleighQuotient_le_reflectionPositivityDefect {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (hneg : ∑ i, ∑ j, v i * A i j * v j < 0) :
    -rayleighQuotient A v ≤ reflectionPositivityDefect A := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hv (Subsingleton.elim v 0)
  have hbdd : BddBelow {r : ℝ | ∃ w : Fin n → ℝ, w ≠ 0 ∧ rayleighQuotient A w = r} := by
    let M : ℝ := ∑ i, ∑ j, |A i j|
    refine ⟨-(2 * M), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw_pos : 0 < ∑ i : Fin n, w i ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
      exact Finset.sum_pos' (fun i _ => sq_nonneg (w i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    rw [rayleighQuotient, le_div_iff₀ hw_pos, neg_mul]
    have habs : |∑ i, ∑ j, w i * A i j * w j| ≤ (2 * M) * ∑ i, w i ^ 2 := by
      have hterm : ∀ i j : Fin n, |w i * A i j * w j| ≤
          |A i j| * w i ^ 2 + |A i j| * w j ^ 2 := by
        intro i j
        have hwi : |w i| * |w j| ≤ w i ^ 2 + w j ^ 2 := by
          nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
        calc |w i * A i j * w j| = |A i j| * (|w i| * |w j|) := by
              simp [abs_mul]; ring
          _ ≤ |A i j| * (w i ^ 2 + w j ^ 2) :=
              mul_le_mul_of_nonneg_left hwi (abs_nonneg _)
          _ = |A i j| * w i ^ 2 + |A i j| * w j ^ 2 := by ring
      have hrow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ M := fun i =>
        Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hcol : ∀ j : Fin n, ∑ i : Fin n, |A i j| ≤ M := fun j => by
        dsimp only [M]
        rw [Finset.sum_comm]
        exact Finset.single_le_sum (f := fun j => ∑ i, |A i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      calc |∑ i, ∑ j, w i * A i j * w j|
          ≤ ∑ i, |∑ j, w i * A i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |w i * A i j * w j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, (|A i j| * w i ^ 2 + |A i j| * w j ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (∑ i, (∑ j, |A i j|) * w i ^ 2) + (∑ j, (∑ i, |A i j|) * w j ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun i j => |A i j| * w j ^ 2)]
            simp only [← Finset.sum_mul]
        _ ≤ (∑ i, M * w i ^ 2) + (∑ j, M * w j ^ 2) :=
            add_le_add
              (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
              (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
        _ = (2 * M) * ∑ i, w i ^ 2 := by
            simp only [← Finset.mul_sum]; ring
    linarith [neg_abs_le (∑ i, ∑ j, w i * A i j * w j)]
  have hle : minRayleigh A ≤ rayleighQuotient A v := by
    rw [minRayleigh, ite_eq_right hn]
    exact csInf_le hbdd ⟨v, hv, rfl⟩
  exact le_trans (neg_le_neg hle) (le_max_right 0 _)

/-- Strict positivity of `reflectionPositivityDefect A` whenever `vᵀ A v < 0` for some `v ≠ 0`. -/
theorem reflectionPositivityDefect_pos_of_neg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (hneg : ∑ i, ∑ j, v i * A i j * v j < 0) :
    0 < reflectionPositivityDefect A := by
  have hnorm_pos : 0 < ∑ i : Fin n, v i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hq : rayleighQuotient A v < 0 := div_neg_of_neg_of_pos hneg hnorm_pos
  linarith [neg_rayleighQuotient_le_reflectionPositivityDefect A hv hneg]

end Defect

section CosineNetwork

/-- The uniform probability measure on `(0, 2π]`, representing the iid bias distribution
`bᵢ ~ U[0, 2π]` of the cosine network. -/
def uniformTwoPiMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- Unfolding lemma for `uniformTwoPiMeasure`. -/
theorem uniformTwoPiMeasure_def :
    uniformTwoPiMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
  rfl

/-- `uniformTwoPiMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformTwoPiMeasure :
    IsProbabilityMeasure uniformTwoPiMeasure where
  measure_univ := by
    rw [uniformTwoPiMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hpi, ENNReal.ofReal_one]

/-- The product probability measure on `(ℝ × ℝ)^N` for a width-`N` cosine network with weight
distribution `ρ : Measure ℝ` and uniform biases `bᵢ ~ U[0, 2π]`. -/
def cosineNetworkMeasure (N : ℕ) (ρ : Measure ℝ) : Measure (Fin N → ℝ × ℝ) :=
  Measure.pi fun _ : Fin N => ρ.prod uniformTwoPiMeasure

/-- Unfolding lemma for `cosineNetworkMeasure`. -/
theorem cosineNetworkMeasure_def (N : ℕ) (ρ : Measure ℝ) :
    cosineNetworkMeasure N ρ = Measure.pi fun _ : Fin N => ρ.prod uniformTwoPiMeasure :=
  rfl

/-- `cosineNetworkMeasure N ρ` is a probability measure whenever `ρ` is. -/
instance instIsProbabilityMeasureCosineNetworkMeasure (N : ℕ) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (cosineNetworkMeasure N ρ) := by
  unfold cosineNetworkMeasure
  infer_instance

/-- A single cosine network feature `gᵢ(x) = √(2 K₀) cos(wᵢ x + bᵢ)`. -/
def cosineNetworkFeature (K0 : ℝ) (wb : ℝ × ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * K0) * Real.cos (wb.1 * x + wb.2)

/-- Unfolding lemma for `cosineNetworkFeature`. -/
theorem cosineNetworkFeature_def (K0 : ℝ) (wb : ℝ × ℝ) (x : ℝ) :
    cosineNetworkFeature K0 wb x = Real.sqrt (2 * K0) * Real.cos (wb.1 * x + wb.2) :=
  rfl

/-- The width-`N` cosine network field `f_N(x) = √(2 K₀ / N) ∑ᵢ cos(wᵢ x + bᵢ)`. -/
def cosineNetworkField (N : ℕ) (K0 : ℝ) (θ : Fin N → ℝ × ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N, cosineNetworkFeature K0 (θ i) x

/-- Unfolding lemma for `cosineNetworkField`. -/
theorem cosineNetworkField_def (N : ℕ) (K0 : ℝ) (θ : Fin N → ℝ × ℝ) (x : ℝ) :
    cosineNetworkField N K0 θ x =
      (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N, cosineNetworkFeature K0 (θ i) x :=
  rfl

/-- A bounded completely monotone target kernel with finitely many masses:
`K(t) = ∑_{q} α_q exp(-m_q |t|)`. -/
def completelyMonotoneFiniteMassKernel {r : ℕ} (α m : Fin r → ℝ) (t : ℝ) : ℝ :=
  ∑ q : Fin r, α q * Real.exp (-m q * |t|)

end CosineNetwork

end Papers.arxiv_2608_21523
