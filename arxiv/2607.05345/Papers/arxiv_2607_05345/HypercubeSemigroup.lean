module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05345.BoolFlipWitness

import Papers.arxiv_2607_05345.DivergenceAndInterpolation
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Concentration.EfronStein

/-!
# Continuous-Time Hypercube Random Walk, Curvature, and Local Poincaré Constant

This module formalizes the continuous-time random walk on the discrete hypercube `Fin n → Bool`
(Example 1 in Francesco Pedrotti and Justin Salez, *The local product condition implies cutoff*,
`arXiv:2607.05345v2`), establishing its generator-algebra regularity, exact Bakry–Émery curvature,
product-law preservation, and Efron–Stein local Poincaré constant $\gamma_\star = \gamma = 2$, in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05345.flipCoord`, `Papers.arxiv_2607_05345.hypercubeGenerator`:
  single-coordinate flip $x \mapsto x^i$ on `Fin n → Bool` and the rate-$n$ hypercube generator
  $L f(x) = \sum_{i=1}^n (f(x^i) - f(x))$.
* `Papers.arxiv_2607_05345.carreDuChamp_hypercubeGenerator`,
  `Papers.arxiv_2607_05345.iterCarreDuChamp_hypercubeGenerator`,
  `Papers.arxiv_2607_05345.two_mul_carreDuChamp_le_iterCarreDuChamp_hypercubeGenerator`:
  closed-form carré du champ $\Gamma f(x) = \frac{1}{2} \sum_{i=1}^n (f(x^i) - f(x))^2$, exact
  mixed-difference identity for $\Gamma_2 f(x)$, and pointwise bound
  $2\,\Gamma f(x) \le \Gamma_2 f(x)$.
* `Papers.arxiv_2607_05345.hypercubeUniform`, `Papers.arxiv_2607_05345.hypercubeSemigroup`,
  `Papers.arxiv_2607_05345.comp_hypercubeSemigroup_pi`,
  `Papers.arxiv_2607_05345.comp_hypercubeSemigroup_dirac`,
  `Papers.arxiv_2607_05345.isGeneratorAlgebra_hypercubeSemigroup`: uniform product law,
  independent coordinate-flip semigroup, preservation of product and Dirac initial laws, and
  verification of `IsGeneratorAlgebra`, `HasCurvatureBound`, `bakryEmeryCurvature = 2` (for
  $1 \le n$), total-variation ergodicity, and short-time deterministic variance vanishing.
* `Papers.arxiv_2607_05345.two_mul_evariance_pi_le_lintegral_carreDuChamp_hypercube`,
  `Papers.arxiv_2607_05345.variance_pi_le_half_integral_carreDuChamp_hypercube`,
  `Papers.arxiv_2607_05345.poincareConst_hypercubeUniform`,
  `Papers.arxiv_2607_05345.localPoincareConst_hypercube_pi`,
  `Papers.arxiv_2607_05345.localPoincareConst_hypercube_dirac`: Efron–Stein variance bound
  under arbitrary product laws on `Fin n → Bool` and exact identities $\gamma_\star = \gamma = 2$
  for $1 \le n$.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 2, Example 1 (lines 231–248): `flipCoord`, `hypercubeGenerator`,
  `carreDuChamp_hypercubeGenerator`, `hypercubeUniform`, `hypercubeSemigroup`,
  `comp_hypercubeSemigroup_pi`, `comp_hypercubeSemigroup_dirac`,
  `isGeneratorAlgebra_hypercubeSemigroup`,
  `variance_pi_le_half_integral_carreDuChamp_hypercube`,
  `poincareConst_hypercubeUniform`, `localPoincareConst_hypercube_pi`,
  `localPoincareConst_hypercube_dirac`.
* Section 2, Proposition 1 and Corollary 1 hypotheses on the hypercube
  (Eq. (10), lines 265, 283–285): `iterCarreDuChamp_hypercubeGenerator`,
  `hasCurvatureBound_hypercubeGenerator`, `bakryEmeryCurvature_hypercubeGenerator`,
  `tendsto_variance_hypercubeSemigroup_dirac_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2607_05345

/-! ### 1. Coordinate Flip, Hypercube Generator, and Iterated Carré du Champ -/

section GeneratorAndCarreDuChamp

/-- Single-coordinate bit flip $x^i$ on `Fin n → Bool`, negating coordinate $i$ and leaving all
other coordinates unchanged. -/
def flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

lemma flipCoord_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i = Function.update x i (!x i) := by rfl

@[simp, grind =] lemma flipCoord_same {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i i = !x i := by rw [flipCoord_def, Function.update_self]

lemma flipCoord_of_ne {n : ℕ} {x : Fin n → Bool} {i j : Fin n} (h : j ≠ i) :
    flipCoord x i j = x j := by rw [flipCoord_def, Function.update_of_ne h]

@[simp, grind =] lemma flipCoord_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [flipCoord_of_ne hj, flipCoord_of_ne hj]

/-- Coordinate flips at distinct indices $i \neq j$ commute. -/
lemma flipCoord_comm {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    flipCoord (flipCoord x i) j = flipCoord (flipCoord x j) i := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · rw [flipCoord_of_ne h, flipCoord_same, flipCoord_same, flipCoord_of_ne h]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [flipCoord_same, flipCoord_of_ne h.symm, flipCoord_of_ne h.symm, flipCoord_same]
    · rw [flipCoord_of_ne hkj, flipCoord_of_ne hki, flipCoord_of_ne hki, flipCoord_of_ne hkj]

/-- Continuous-time hypercube random-walk generator
$(L f)(x) = \sum_{i=1}^n (f(x^i) - f(x))$ on `Fin n → Bool`. -/
def hypercubeGenerator (n : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (f (flipCoord x i) - f x)

lemma hypercubeGenerator_def (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    hypercubeGenerator n f = fun x ↦ ∑ i : Fin n, (f (flipCoord x i) - f x) := by rfl

@[simp, grind =] lemma hypercubeGenerator_apply (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    hypercubeGenerator n f x = ∑ i : Fin n, (f (flipCoord x i) - f x) := by rfl

/-- Closed-form bilinear carré du champ of `hypercubeGenerator`:
$\Gamma(f, g)(x) = \frac{1}{2} \sum_{i=1}^n (f(x^i) - f(x))(g(x^i) - g(x))$. -/
lemma bilinearCarreDuChamp_hypercubeGenerator (n : ℕ) (f g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    bilinearCarreDuChamp (hypercubeGenerator n) f g x =
      (1 / 2 : ℝ) * ∑ i : Fin n, (f (flipCoord x i) - f x) * (g (flipCoord x i) - g x) := by
  rw [bilinearCarreDuChamp_apply, hypercubeGenerator_apply, hypercubeGenerator_apply,
    hypercubeGenerator_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.mul_apply]
  ring

/-- Closed-form diagonal carré du champ of `hypercubeGenerator`:
$\Gamma f(x) = \frac{1}{2} \sum_{i=1}^n (f(x^i) - f(x))^2$. -/
theorem carreDuChamp_hypercubeGenerator (n : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    carreDuChamp (hypercubeGenerator n) f x =
      (1 / 2 : ℝ) * ∑ i : Fin n, (f (flipCoord x i) - f x) ^ 2 := by
  rw [carreDuChamp_eq_bilinearCarreDuChamp, bilinearCarreDuChamp_hypercubeGenerator]
  simp_rw [sq]

/-- Exact mixed-difference decomposition of the iterated carré du champ of `hypercubeGenerator`:
$\Gamma_2 f(x) = 2\,\Gamma f(x) + \frac{1}{4} \sum_{i} \sum_{j \neq i}
(f(x^{i,j}) - f(x^i) - f(x^j) + f(x))^2$. -/
theorem iterCarreDuChamp_hypercubeGenerator (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    iterCarreDuChamp (hypercubeGenerator n) f x =
      2 * carreDuChamp (hypercubeGenerator n) f x +
        (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (f (flipCoord (flipCoord x i) j) - f (flipCoord x i) -
            f (flipCoord x j) + f x) ^ 2 := by
  let D : Fin n → Fin n → ℝ := fun i j ↦
    f (flipCoord (flipCoord x i) j) - f (flipCoord x i) - f (flipCoord x j) + f x
  have hD_symm : ∀ {i j : Fin n}, i ≠ j → D i j = D j i := fun {i j} hij ↦ by
    dsimp only [D]
    rw [flipCoord_comm x hij]
    ring
  have hLΓ : hypercubeGenerator n (carreDuChamp (hypercubeGenerator n) f) x =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((f (flipCoord (flipCoord x i) j) - f (flipCoord x i)) ^ 2 -
          (f (flipCoord x j) - f x) ^ 2) := by
    rw [hypercubeGenerator_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [carreDuChamp_hypercubeGenerator, carreDuChamp_hypercubeGenerator, ← mul_sub,
      ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      flipCoord_flipCoord]
    have hdiag : (f x - f (flipCoord x i)) ^ 2 - (f (flipCoord x i) - f x) ^ 2 = 0 := by ring
    rw [hdiag, zero_add]
  have hΓLf : bilinearCarreDuChamp (hypercubeGenerator n) f (hypercubeGenerator n f) x =
      -(∑ i : Fin n, (f (flipCoord x i) - f x) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (f (flipCoord x i) - f x) * D i j := by
    rw [bilinearCarreDuChamp_hypercubeGenerator, Finset.mul_sum]
    have hterm : ∀ i : Fin n,
        (1 / 2 : ℝ) * ((f (flipCoord x i) - f x) *
            (hypercubeGenerator n f (flipCoord x i) - hypercubeGenerator n f x)) =
          -(f (flipCoord x i) - f x) ^ 2 +
            (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (f (flipCoord x i) - f x) * D i j := by
      intro i
      rw [hypercubeGenerator_apply, hypercubeGenerator_apply, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), flipCoord_flipCoord]
      have hsum_d :
          (f (flipCoord x i) - f x) *
              ∑ j ∈ Finset.univ.erase i,
                ((f (flipCoord (flipCoord x i) j) - f (flipCoord x i)) -
                  (f (flipCoord x j) - f x)) =
            ∑ j ∈ Finset.univ.erase i, (f (flipCoord x i) - f x) * D i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [D]; ring
      rw [mul_add, ← hsum_d]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hcancel : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f (flipCoord x j) - f x) * D i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f (flipCoord x i) - f x) * D i j := by
    have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f (flipCoord x j) - f x) * D i j) =
        ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else (f (flipCoord x j) - f x) * D i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f (flipCoord x i) - f x) * D i j) =
        ∑ j : Fin n, ∑ i : Fin n, if i = j then 0 else (f (flipCoord x j) - f x) * D j i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp only [hji, hji.symm, ↓reduceIte, hD_symm hji.symm]
  have hsq : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      (f (flipCoord (flipCoord x i) j) - f (flipCoord x i)) ^ 2 - (f (flipCoord x j) - f x) ^ 2 =
        2 * ((f (flipCoord x j) - f x) * D i j) + D i j ^ 2 := fun i j _ ↦ by
    dsimp only [D]; ring
  have hsum_sq : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((f (flipCoord (flipCoord x i) j) - f (flipCoord x i)) ^ 2 -
        (f (flipCoord x j) - f x) ^ 2)) =
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f (flipCoord x i) - f x) * D i j) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j ^ 2 := by
    calc _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (2 * ((f (flipCoord x j) - f x) * D i j) + D i j ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hsq i)
      _ = (∑ i : Fin n, 2 * ∑ j ∈ Finset.univ.erase i, (f (flipCoord x j) - f x) * D i j) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [← Finset.mul_sum, hcancel]
  rw [iterCarreDuChamp_apply, hLΓ, hΓLf, hsum_sq, carreDuChamp_hypercubeGenerator]
  dsimp only [D]
  ring

/-- Pointwise Bakry–Émery curvature inequality $2\,\Gamma f(x) \le \Gamma_2 f(x)$ on the discrete
hypercube `Fin n → Bool`. -/
theorem two_mul_carreDuChamp_le_iterCarreDuChamp_hypercubeGenerator (n : ℕ)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    2 * carreDuChamp (hypercubeGenerator n) f x ≤
      iterCarreDuChamp (hypercubeGenerator n) f x := by
  rw [iterCarreDuChamp_hypercubeGenerator]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (f (flipCoord (flipCoord x i) j) - f (flipCoord x i) - f (flipCoord x j) + f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end GeneratorAndCarreDuChamp

/-! ### 2. Hypercube Semigroup, Uniform Law, Product Preservation, and Curvature -/

section SemigroupAndUniform

/-- Uniform product probability measure $\mathrm{Ber}(1/2)^{\otimes n}$ on `Fin n → Bool`. -/
noncomputable def hypercubeUniform (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ boolUniformMeasure

lemma hypercubeUniform_def (n : ℕ) :
    hypercubeUniform n = Measure.pi fun _ : Fin n ↦ boolUniformMeasure := by rfl

/-- `ProbabilityTheory.hypercubeUniform n` is a probability measure on `Fin n → Bool`. -/
instance instIsProbabilityMeasureHypercubeUniform (n : ℕ) :
    IsProbabilityMeasure (hypercubeUniform n) := by
  rw [hypercubeUniform_def]; infer_instance

private lemma measure_pi_singleton {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ i, SigmaFinite (ν i)] (x : Fin n → Bool) :
    Measure.pi ν {x} = ∏ i : Fin n, ν i {x i} := by
  have hset : ({x} : Set (Fin n → Bool)) = Set.pi Set.univ fun i ↦ {x i} := by
    ext y; simp [funext_iff]
  rw [hset, Measure.pi_pi]

private lemma boolUniformMeasure_singleton (b : Bool) :
    boolUniformMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [boolUniformMeasure_def]
  cases b <;> simp [one_div]

/-- Every vertex $x \in \{0, 1\}^n$ has mass $2^{-n}$ under `hypercubeUniform n`. -/
theorem hypercubeUniform_singleton (n : ℕ) (x : Fin n → Bool) :
    hypercubeUniform n {x} = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [hypercubeUniform_def, measure_pi_singleton]
  simp [boolUniformMeasure_singleton]

private lemma hypercubeUniform_singleton_ne_zero (n : ℕ) (x : Fin n → Bool) :
    hypercubeUniform n {x} ≠ 0 := by
  rw [hypercubeUniform_singleton]
  exact pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

/-- Every measure on `Fin n → Bool` is absolutely continuous with respect to `hypercubeUniform n`.
-/
theorem absolutelyContinuous_hypercubeUniform (n : ℕ) (μ : Measure (Fin n → Bool)) :
    μ ≪ hypercubeUniform n :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (hypercubeUniform_singleton_ne_zero n)

/-- `hypercubeGenerator n` satisfies the Bakry–Émery curvature bound $\mathrm{CD}(2, \infty)$ on
the full observable algebra `⊤`. -/
theorem hasCurvatureBound_hypercubeGenerator (n : ℕ) :
    HasCurvatureBound (hypercubeGenerator n) (hypercubeUniform n) ⊤ 2 :=
  hasCurvatureBound_iff.mpr fun f _ ↦ Eventually.of_forall
    (two_mul_carreDuChamp_le_iterCarreDuChamp_hypercubeGenerator n f)

/-- For $1 \le n$, the exact Bakry–Émery curvature of `hypercubeGenerator n` is $2$. -/
theorem bakryEmeryCurvature_hypercubeGenerator {n : ℕ} (hn : 1 ≤ n) :
    bakryEmeryCurvature (hypercubeGenerator n) (hypercubeUniform n) ⊤ = ((2 : ℝ) : EReal) := by
  refine le_antisymm (bakryEmeryCurvature_le_iff.mpr fun κ hκ ↦ ?_)
    (coe_le_bakryEmeryCurvature (hasCurvatureBound_hypercubeGenerator n))
  let i₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → Bool) → ℝ := fun x ↦ if x i₀ then 1 else 0
  let x₀ : Fin n → Bool := fun _ ↦ false
  have hae := (hasCurvatureBound_iff.mp hκ) f Algebra.mem_top
  rw [Filter.Eventually, mem_ae_iff] at hae
  have hx₀ : κ * carreDuChamp (hypercubeGenerator n) f x₀ ≤
      iterCarreDuChamp (hypercubeGenerator n) f x₀ := by
    by_contra hnot
    have hle : hypercubeUniform n {x₀} ≤
        hypercubeUniform n {x | κ * carreDuChamp (hypercubeGenerator n) f x ≤
          iterCarreDuChamp (hypercubeGenerator n) f x}ᶜ :=
      measure_mono (singleton_subset_iff.mpr hnot)
    rw [hae] at hle
    exact hypercubeUniform_singleton_ne_zero n x₀ (nonpos_iff_eq_zero.mp hle)
  have hΓ : carreDuChamp (hypercubeGenerator n) f x₀ = 1 / 2 := by
    rw [carreDuChamp_hypercubeGenerator, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : (f (flipCoord x₀ i₀) - f x₀) ^ 2 = 1 := by simp [f, x₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (f (flipCoord x₀ i) - f x₀) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hne : i₀ ≠ i := (Finset.mem_erase.mp hi).1.symm
        simp [f, flipCoord_of_ne hne]
    rw [h0, hrest]; ring
  have hΓ2 : iterCarreDuChamp (hypercubeGenerator n) f x₀ = 1 := by
    rw [iterCarreDuChamp_hypercubeGenerator, hΓ]
    have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (f (flipCoord (flipCoord x₀ i) j) - f (flipCoord x₀ i) -
          f (flipCoord x₀ j) + f x₀) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hij : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases eq_or_ne j i₀ with rfl | hj0
        · rw [flipCoord_comm x₀ hij.symm]
          have h1 : flipCoord (flipCoord x₀ i₀) i i₀ = flipCoord x₀ i₀ i₀ :=
            flipCoord_of_ne hij
          have h2 : flipCoord x₀ i i₀ = false := flipCoord_of_ne hij
          dsimp only [f]
          rw [h1, h2]
          simp [x₀]
        · rcases eq_or_ne i i₀ with rfl | hi0
          · have h1 : flipCoord (flipCoord x₀ i₀) j i₀ = flipCoord x₀ i₀ i₀ :=
              flipCoord_of_ne hj0.symm
            have h2 : flipCoord x₀ j i₀ = false := flipCoord_of_ne hj0.symm
            dsimp only [f]
            rw [h1, h2]
            simp [x₀]
          · have h1 : flipCoord (flipCoord x₀ i) j i₀ = false := by
              rw [flipCoord_of_ne hj0.symm, flipCoord_of_ne hi0.symm]
            have h2 : flipCoord x₀ i i₀ = false := flipCoord_of_ne hi0.symm
            have h3 : flipCoord x₀ j i₀ = false := flipCoord_of_ne hj0.symm
            simp only [f, h1, h2, h3]
            norm_num
    rw [hoff]; ring
  rw [hΓ, hΓ2] at hx₀
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Continuous-time Markov transition semigroup of the hypercube random walk on `Fin n → Bool`,
evolving each coordinate independently via `boolFlipSemigroup t`. -/
noncomputable def hypercubeSemigroup (n : ℕ) (t : ℝ) :
    Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.ofFunOfCountable fun x ↦ Measure.pi fun i : Fin n ↦ boolFlipSemigroup t (x i)

lemma hypercubeSemigroup_def (n : ℕ) (t : ℝ) :
    hypercubeSemigroup n t =
      Kernel.ofFunOfCountable fun x ↦ Measure.pi fun i : Fin n ↦ boolFlipSemigroup t (x i) := by
  rfl

@[simp, grind =] lemma hypercubeSemigroup_apply (n : ℕ) (t : ℝ) (x : Fin n → Bool) :
    hypercubeSemigroup n t x = Measure.pi fun i : Fin n ↦ boolFlipSemigroup t (x i) := by rfl

private lemma isMarkovKernel_boolFlipSemigroup_all (t : ℝ) :
    IsMarkovKernel (boolFlipSemigroup t) := by
  rcases le_or_gt 0 t with ht | ht
  · exact isMarkovSemigroup_boolFlipSemigroup.isMarkovKernel ht
  · have heq : boolFlipSemigroup t = boolFlipSemigroup 0 := by
      ext b E _
      rw [boolFlipSemigroup_apply, boolFlipSemigroup_apply, max_eq_right ht.le, max_self]
    rw [heq]
    exact isMarkovSemigroup_boolFlipSemigroup.isMarkovKernel le_rfl

/-- `hypercubeSemigroup n t` is a Markov transition kernel for every $t \in \mathbb{R}$. -/
instance instIsMarkovKernelHypercubeSemigroup (n : ℕ) (t : ℝ) :
    IsMarkovKernel (hypercubeSemigroup n t) := by
  have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
  refine ⟨fun x ↦ ?_⟩
  rw [hypercubeSemigroup_apply]
  infer_instance

/-- **Product-law preservation**: pushing any product probability measure `Measure.pi ν` on
`Fin n → Bool` forward along `hypercubeSemigroup n t` yields the product of the single-coordinate
evolutions `(boolFlipSemigroup t) ∘ₘ (ν i)`. -/
theorem comp_hypercubeSemigroup_pi {n : ℕ} (t : ℝ) (ν : Fin n → Measure Bool)
    [∀ i, IsProbabilityMeasure (ν i)] :
    (hypercubeSemigroup n t) ∘ₘ Measure.pi ν =
      Measure.pi fun i : Fin n ↦ (boolFlipSemigroup t) ∘ₘ (ν i) := by
  have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (hypercubeSemigroup n t).aemeasurable,
    lintegral_fintype, measure_pi_singleton]
  have hcoord : ∀ i : Fin n, ((boolFlipSemigroup t) ∘ₘ (ν i)) {y i} =
      ∑ b : Bool, boolFlipSemigroup t b {y i} * ν i {b} := fun i ↦ by
    rw [Measure.bind_apply (measurableSet_singleton (y i)) (boolFlipSemigroup t).aemeasurable,
      lintegral_fintype]
  simp_rw [hypercubeSemigroup_apply, measure_pi_singleton, ← Finset.prod_mul_distrib, hcoord]
  exact (Fintype.prod_sum fun i b ↦ boolFlipSemigroup t b {y i} * ν i {b}).symm

/-- **Deterministic start product law**: starting from $\delta_{x_0}$, the time-$t$ law under
`hypercubeSemigroup n t` is the product measure $\bigotimes_{i=1}^n P_t^{\mathrm{Bool}}(x_{0,i},
\cdot)$. -/
theorem comp_hypercubeSemigroup_dirac {n : ℕ} (t : ℝ) (x₀ : Fin n → Bool) :
    (hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀ =
      Measure.pi fun i : Fin n ↦ boolFlipSemigroup t (x₀ i) := by
  have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (hypercubeSemigroup n t).aemeasurable,
    lintegral_dirac' _ Measurable.of_discrete, hypercubeSemigroup_apply]

/-- `hypercubeSemigroup n` is a continuous-time Markov semigroup on `Fin n → Bool`. -/
theorem isMarkovSemigroup_hypercubeSemigroup (n : ℕ) :
    IsMarkovSemigroup (hypercubeSemigroup n) := by
  refine isMarkovSemigroup_iff.mpr ⟨fun t _ ↦ inferInstance, ?_, fun s hs t ht ↦ ?_⟩
  · ext x : 1
    refine Measure.ext_of_singleton fun y ↦ ?_
    have : IsMarkovKernel (boolFlipSemigroup 0) := isMarkovKernel_boolFlipSemigroup_all 0
    rw [hypercubeSemigroup_apply, measure_pi_singleton, Kernel.id_apply,
      isMarkovSemigroup_boolFlipSemigroup.zero_eq_id]
    simp only [Kernel.id_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp hxy
      rw [Measure.dirac_apply' x (measurableSet_singleton y)]
      simp only [Set.mem_singleton_iff, Set.indicator_apply, Ne.symm hxy, ↓reduceIte]
      have hcoord0 : Measure.dirac (x i) ({y i} : Set Bool) = 0 := by
        rw [Measure.dirac_apply' (x i) (measurableSet_singleton (y i))]
        simp [Ne.symm hi]
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ i) hcoord0]
  · ext x : 1
    have : IsMarkovKernel (boolFlipSemigroup s) :=
      isMarkovSemigroup_boolFlipSemigroup.isMarkovKernel hs
    have : IsMarkovKernel (boolFlipSemigroup t) :=
      isMarkovSemigroup_boolFlipSemigroup.isMarkovKernel ht
    rw [Kernel.comp_apply, hypercubeSemigroup_apply (n := n) (t := s) (x := x),
      comp_hypercubeSemigroup_pi t (fun i ↦ boolFlipSemigroup s (x i)),
      hypercubeSemigroup_apply]
    have hfun : (fun i ↦ (boolFlipSemigroup (s + t)) (x i)) =
        fun i ↦ (boolFlipSemigroup t) ∘ₘ ((boolFlipSemigroup s) (x i)) :=
      funext fun i ↦ isMarkovSemigroup_boolFlipSemigroup.comp_apply hs ht (x i)
    rw [hfun]

/-- `hypercubeUniform n` is invariant under `hypercubeSemigroup n t` for all $t \in \mathbb{R}$. -/
theorem invariant_hypercubeSemigroup_hypercubeUniform (n : ℕ) (t : ℝ) :
    (hypercubeSemigroup n t).Invariant (hypercubeUniform n) := by
  change (hypercubeSemigroup n t) ∘ₘ (hypercubeUniform n) = hypercubeUniform n
  rw [hypercubeUniform_def, comp_hypercubeSemigroup_pi]
  have hfun : (fun i : Fin n ↦ (boolFlipSemigroup t) ∘ₘ boolUniformMeasure) =
      fun _ : Fin n ↦ boolUniformMeasure :=
    funext fun _ ↦ (invariant_boolFlipSemigroup_boolUniformMeasure t).def
  rw [hfun]

private noncomputable def coordTransWeight (b y : Bool) (t : ℝ) : ℝ :=
  if y = b then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2

private lemma coordTransWeight_nonneg {b y : Bool} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ coordTransWeight b y t := by
  dsimp only [coordTransWeight]
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  split_ifs <;> linarith

private lemma boolFlipSemigroup_singleton_of_nonneg {t : ℝ} (ht : 0 ≤ t) (b y : Bool) :
    boolFlipSemigroup t b {y} = ENNReal.ofReal (coordTransWeight b y t) := by
  rw [boolFlipSemigroup_apply, max_eq_left ht, boolFlipKernel_apply]
  dsimp only [coordTransWeight]
  cases b <;> cases y <;> simp <;> ring_nf

private lemma hypercubeSemigroup_singleton_of_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin n → Bool) :
    hypercubeSemigroup n t x {y} =
      ENNReal.ofReal (∏ i : Fin n, coordTransWeight (x i) (y i) t) := by
  have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
  rw [hypercubeSemigroup_apply, measure_pi_singleton]
  simp_rw [boolFlipSemigroup_singleton_of_nonneg ht]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ coordTransWeight_nonneg ht).symm

private lemma hypercubeSemigroup_real_singleton_of_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin n → Bool) :
    (hypercubeSemigroup n t x).real {y} = ∏ i : Fin n, coordTransWeight (x i) (y i) t := by
  rw [measureReal_def, hypercubeSemigroup_singleton_of_nonneg ht,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ coordTransWeight_nonneg ht)]

private lemma memLp_top_of_fintype {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    MemLp f ⊤ μ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let M : ℝ := ∑ x : α, |f x|
  refine memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)

private lemma hasDerivAt_coordTransWeight (b y : Bool) :
    HasDerivAt (coordTransWeight b y) (if y = b then -1 else 1) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    simpa using hlin.exp
  change HasDerivAt (fun t ↦ if y = b then (1 + Real.exp (-2 * t)) / 2
    else (1 - Real.exp (-2 * t)) / 2) (if y = b then -1 else 1) 0
  split_ifs
  · convert (hexp.const_add 1).div_const 2 using 1; norm_num
  · convert (hexp.const_sub 1).div_const 2 using 1; norm_num

private lemma tendsto_slope_markovStepOp_hypercubeSemigroup (n : ℕ)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (markovStepOp (hypercubeSemigroup n t) f x - f x))
      (𝓝[>] 0) (𝓝 (hypercubeGenerator n f x)) := by
  let G : ℝ → ℝ := fun t ↦ ∑ y : Fin n → Bool,
    (∏ i : Fin n, coordTransWeight (x i) (y i) t) * f y
  have hG0 : G 0 = f x := by
    dsimp only [G, coordTransWeight]
    simp only [mul_zero, Real.exp_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hx : (∏ i : Fin n, (if x i = x i then (1 + 1) / 2 else (1 - 1) / 2 : ℝ)) * f x = f x := by
      simp
    have hne : ∑ y ∈ Finset.univ.erase x,
        (∏ i : Fin n, (if y i = x i then (1 + 1) / 2 else (1 - 1) / 2 : ℝ)) * f y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hy).1
        have hp0 : (∏ j : Fin n, (if y j = x j then (1 + 1) / 2 else (1 - 1) / 2 : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hp0, zero_mul]
    rw [hx, hne, add_zero]
  have hG_deriv : HasDerivAt G
      (∑ y : Fin n → Bool, (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (y j) 0) *
          (if y i = x i then -1 else 1)) * f y) 0 := by
    have hprod_deriv : ∀ y : Fin n → Bool,
        HasDerivAt (fun t ↦ ∏ i : Fin n, coordTransWeight (x i) (y i) t)
          (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (y j) 0) *
            (if y i = x i then -1 else 1)) 0 := fun y ↦ by
      simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun i t ↦ coordTransWeight (x i) (y i) t)
        (fun i _ ↦ hasDerivAt_coordTransWeight (x i) (y i))
    have hterm_deriv : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
        HasDerivAt (fun t ↦ (∏ i : Fin n, coordTransWeight (x i) (y i) t) * f y)
          ((∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (y j) 0) *
            (if y i = x i then -1 else 1)) * f y) 0 :=
      fun y _ ↦ (hprod_deriv y).mul_const (f y)
    simpa only [Finset.sum_apply] using HasDerivAt.fun_sum hterm_deriv
  have hsum_eq : (∑ y : Fin n → Bool, (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (y j) 0) *
          (if y i = x i then -1 else 1)) * f y) =
      hypercubeGenerator n f x := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, hypercubeGenerator_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne_flip : flipCoord x i ≠ x := fun h ↦ by
      have hi := congrFun h i
      rw [flipCoord_same] at hi
      cases x i <;> simp at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_flip, Finset.mem_univ _⟩)]
    have term_x : (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (x j) 0) *
        (if x i = x i then -1 else 1) * f x = -f x := by
      simp [coordTransWeight]
    have term_flip : (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (flipCoord x i j) 0) *
        (if flipCoord x i i = x i then -1 else 1) * f (flipCoord x i) = f (flipCoord x i) := by
      have hp : (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (flipCoord x i j) 0) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [flipCoord_of_ne (Finset.mem_erase.mp hj).1]
          simp [coordTransWeight]
      have hne_b : flipCoord x i i ≠ x i := by rw [flipCoord_same]; cases x i <;> simp
      rw [hp, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne_b)]; ring
    have term_rest : ∑ y ∈ (Finset.univ.erase x).erase (flipCoord x i),
        (∏ j ∈ Finset.univ.erase i, coordTransWeight (x j) (y j) 0) *
          (if y i = x i then -1 else 1) * f y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hy_ne_flip : y ≠ flipCoord x i := (Finset.mem_erase.mp hy).1
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hex : ∃ j ∈ Finset.univ.erase i, y j ≠ x j := by
          by_contra hall
          push Not at hall
          rcases eq_or_ne (y i) (x i) with hyi | hyi
          · refine hy_ne_x (funext fun j ↦ ?_)
            rcases eq_or_ne j i with rfl | hji
            · exact hyi
            · exact hall j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          · refine hy_ne_flip (funext fun j ↦ ?_)
            rcases eq_or_ne j i with rfl | hji
            · rw [flipCoord_same]; cases hx_val : x j <;> cases hy_val : y j <;> simp_all
            · rw [flipCoord_of_ne hji]
              exact hall j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        obtain ⟨j, hj, hyj⟩ := hex
        have hp0 : (∏ k ∈ Finset.univ.erase i, coordTransWeight (x k) (y k) 0) = 0 :=
          Finset.prod_eq_zero hj (by simp [coordTransWeight, hyj])
        rw [hp0, zero_mul, zero_mul]
    rw [term_x, term_flip, term_rest]; ring
  rw [hsum_eq] at hG_deriv
  have hslope := hG_deriv.tendsto_slope_zero_right
  simp only [zero_add, hG0, smul_eq_mul] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [markovStepOp_apply, integral_fintype ((memLp_top_of_fintype _ f).integrable le_top)]
  simp_rw [hypercubeSemigroup_real_singleton_of_nonneg ht.le, smul_eq_mul]
  rfl

/-- `(hypercubeSemigroup n, hypercubeGenerator n, hypercubeUniform n, ⊤)` satisfies all standing
assumptions of `IsGeneratorAlgebra` on `Fin n → Bool`. -/
theorem isGeneratorAlgebra_hypercubeSemigroup (n : ℕ) :
    IsGeneratorAlgebra (hypercubeSemigroup n) (hypercubeGenerator n) (hypercubeUniform n) ⊤ := by
  refine isGeneratorAlgebra_iff.mpr
    ⟨isMarkovSemigroup_hypercubeSemigroup n, inferInstance,
      fun t _ ↦ invariant_hypercubeSemigroup_hypercubeUniform n t,
      fun f _ ↦ ⟨Measurable.of_discrete, memLp_top_of_fintype _ f⟩,
      fun f _ ↦ ⟨Measurable.of_discrete,
        (memLp_top_of_fintype _ (hypercubeGenerator n f)).mono_exponent le_top, ?_⟩,
      fun _ _ _ _ ↦ Algebra.mem_top,
      fun g _ ε hε ↦ ⟨g, Algebra.mem_top, by simp [ENNReal.ofReal_pos.mpr hε]⟩⟩
  let Δ : ℝ → (Fin n → Bool) → ℝ := fun t x ↦
    t⁻¹ * (markovStepOp (hypercubeSemigroup n t) f x - f x) - hypercubeGenerator n f x
  have hpt : ∀ x : Fin n → Bool, Tendsto (fun t ↦ ENNReal.ofReal |Δ t x|) (𝓝[>] 0) (𝓝 0) :=
    fun x ↦ by
      have hsub :=
        (tendsto_slope_markovStepOp_hypercubeSemigroup n f x).sub
          (tendsto_const_nhds (x := hypercubeGenerator n f x))
      rw [sub_self] at hsub
      have h0 : ENNReal.ofReal |(0 : ℝ)| = 0 := by simp
      exact h0 ▸ ((ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp hsub)
  have hsum_tend : Tendsto (fun t ↦ ∑ x : Fin n → Bool, ENNReal.ofReal |Δ t x|) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun x _ ↦ hpt x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦ ?_)
  refine (eLpNorm_le_eLpNorm_of_exponent_le (μ := hypercubeUniform n) (f := Δ t) le_top).trans ?_
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact Finset.single_le_sum (f := fun y ↦ ENNReal.ofReal |Δ t y|)
    (fun _ _ ↦ zero_le) (Finset.mem_univ x)

private lemma probTvDist_le_sum_abs_singleton {n : ℕ} (μ ν : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ ∑ y : Fin n → Bool, |μ.real {y} - ν.real {y}| := by
  classical
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let S : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ B)
    have hB_eq : B = ⋃ y ∈ S, ({y} : Set (Fin n → Bool)) := by
      ext y; simp [S]
    have hμB : μ.real B = ∑ y ∈ S, μ.real {y} := by
      rw [hB_eq, measureReal_biUnion_finset
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
    have hνB : ν.real B = ∑ y ∈ S, ν.real {y} := by
      rw [hB_eq, measureReal_biUnion_finset
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
    rw [hμB, hνB, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun y ↦ abs_nonneg _)
  · rw [ciSup_neg hB, Real.sSup_empty]
    exact Finset.sum_nonneg fun y _ ↦ abs_nonneg (μ.real {y} - ν.real {y})

/-- Total-variation ergodicity of `hypercubeSemigroup n`: from any initial probability measure
`μ₀` on `Fin n → Bool`, `probTvDist ((hypercubeSemigroup n t) ∘ₘ μ₀) (hypercubeUniform n) → 0` as
`t → +∞`. -/
theorem tendsto_probTvDist_hypercubeSemigroup (n : ℕ) (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] :
    Tendsto (fun t ↦ probTvDist ((hypercubeSemigroup n t) ∘ₘ μ₀) (hypercubeUniform n))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
  have hw : ∀ b y : Bool, Tendsto (coordTransWeight b y) atTop (𝓝 (1 / 2)) := fun b y ↦ by
    change Tendsto (fun t ↦ if y = b then (1 + Real.exp (-2 * t)) / 2
      else (1 - Real.exp (-2 * t)) / 2) atTop (𝓝 (1 / 2))
    split_ifs
    · convert (hexp.const_add 1).div_const 2 using 2; norm_num
    · convert (hexp.const_sub 1).div_const 2 using 2; norm_num
  have hprod : ∀ x y : Fin n → Bool,
      Tendsto (fun t ↦ ∏ i : Fin n, coordTransWeight (x i) (y i) t) atTop
        (𝓝 ((1 / 2 : ℝ) ^ n)) := fun x y ↦ by
    simpa using tendsto_finsetProd Finset.univ fun i _ ↦ hw (x i) (y i)
  have hμ₀_sum : ∑ x : Fin n → Bool, μ₀.real {x} = 1 := by
    have huniv : (Set.univ : Set (Fin n → Bool)) =
        ⋃ x ∈ Finset.univ, ({x} : Set (Fin n → Bool)) := by
      ext x; simp
    have hr := probReal_univ (μ := μ₀)
    rwa [huniv, measureReal_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)] at hr
  have hπ_real : ∀ y : Fin n → Bool, (hypercubeUniform n).real {y} = (1 / 2 : ℝ) ^ n := fun y ↦ by
    rw [measureReal_def, hypercubeUniform_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hsing : ∀ y : Fin n → Bool,
      Tendsto (fun t ↦ |((hypercubeSemigroup n t) ∘ₘ μ₀).real {y} -
        (hypercubeUniform n).real {y}|) atTop (𝓝 0) := fun y ↦ by
    have hlim : Tendsto (fun t ↦ ∑ x : Fin n → Bool,
        μ₀.real {x} * ∏ i : Fin n, coordTransWeight (x i) (y i) t) atTop
        (𝓝 ((hypercubeUniform n).real {y})) := by
      have h1 := tendsto_finsetSum Finset.univ fun x _ ↦ (hprod x y).const_mul (μ₀.real {x})
      rw [← Finset.sum_mul, hμ₀_sum, one_mul, ← hπ_real y] at h1
      exact h1
    have hdiff := (hlim.sub (tendsto_const_nhds (x := (hypercubeUniform n).real {y}))).abs
    rw [sub_self, abs_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hbind : ((hypercubeSemigroup n t) ∘ₘ μ₀).real {y} =
        ∑ x : Fin n → Bool, μ₀.real {x} * ∏ i : Fin n, coordTransWeight (x i) (y i) t := by
      rw [measureReal_def, Measure.bind_apply (measurableSet_singleton y)
        (hypercubeSemigroup n t).aemeasurable, lintegral_fintype,
        ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hypercubeSemigroup_real_singleton_of_nonneg ht, mul_comm]
    rw [hbind]
  have hsum : Tendsto (fun t ↦ ∑ y : Fin n → Bool,
      |((hypercubeSemigroup n t) ∘ₘ μ₀).real {y} - (hypercubeUniform n).real {y}|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun y _ ↦ hsing y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun t ↦ probTvDist_nonneg _ _)
    (Eventually.of_forall fun t ↦ probTvDist_le_sum_abs_singleton _ _)

/-- Short-time deterministic variance vanishing: for every observable
`f : (Fin n → Bool) → ℝ` and initial state `x₀`, the variance of `f` under
`(hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀` tends to `0` as `t → 0⁺`. -/
theorem tendsto_variance_hypercubeSemigroup_dirac_zero (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (x₀ : Fin n → Bool) :
    Tendsto (fun t ↦ variance f ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hstep : ∀ g : (Fin n → Bool) → ℝ,
      Tendsto (fun t ↦ ∫ y, g y ∂((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀))
        (𝓝[>] 0) (𝓝 (g x₀)) := fun g ↦ by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-2 * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have h0 : Real.exp (-2 * (0 : ℝ)) = 1 := by simp
      exact h0 ▸ (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hw0 : ∀ b y : Bool,
        Tendsto (coordTransWeight b y) (𝓝[>] 0) (𝓝 (if y = b then 1 else 0)) := fun b y ↦ by
      change Tendsto (fun t ↦ if y = b then (1 + Real.exp (-2 * t)) / 2
        else (1 - Real.exp (-2 * t)) / 2) (𝓝[>] 0) (𝓝 (if y = b then 1 else 0))
      split_ifs
      · convert (hexp0.const_add 1).div_const 2 using 2; norm_num
      · convert (hexp0.const_sub 1).div_const 2 using 2; norm_num
    have hprod0 : ∀ y : Fin n → Bool,
        Tendsto (fun t ↦ ∏ i : Fin n, coordTransWeight (x₀ i) (y i) t) (𝓝[>] 0)
          (𝓝 (if y = x₀ then 1 else 0)) := fun y ↦ by
      have hp := tendsto_finsetProd Finset.univ fun i _ ↦ hw0 (x₀ i) (y i)
      have heq : (∏ i : Fin n, (if y i = x₀ i then (1 : ℝ) else 0)) =
          if y = x₀ then 1 else 0 := by
        by_cases h : y = x₀
        · subst h; simp
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rwa [heq] at hp
    have hsum0 : Tendsto (fun t ↦ ∑ y : Fin n → Bool,
        (∏ i : Fin n, coordTransWeight (x₀ i) (y i) t) * g y) (𝓝[>] 0) (𝓝 (g x₀)) := by
      have hs := tendsto_finsetSum Finset.univ fun y _ ↦ (hprod0 y).mul_const (g y)
      simpa using hs
    refine hsum0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
    rw [comp_hypercubeSemigroup_dirac, ← hypercubeSemigroup_apply,
      integral_fintype ((memLp_top_of_fintype _ g).integrable le_top)]
    simp_rw [hypercubeSemigroup_real_singleton_of_nonneg ht.le, smul_eq_mul]
  have hvar_lim : Tendsto (fun t ↦
      (∫ y, (f y) ^ 2 ∂((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀)) -
        (∫ y, f y ∂((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀)) ^ 2)
      (𝓝[>] 0) (𝓝 ((f x₀) ^ 2 - (f x₀) ^ 2)) :=
    (hstep (fun y ↦ (f y) ^ 2)).sub ((hstep f).pow 2)
  rw [sub_self] at hvar_lim
  refine hvar_lim.congr' (Eventually.of_forall fun t ↦ ?_)
  exact (variance_eq_sub ((memLp_top_of_fintype _ f).mono_exponent le_top)).symm

end SemigroupAndUniform

/-! ### 3. Efron–Stein Inequality and Exact Poincaré Constants -/

section EfronSteinAndPoincare

private lemma bool_prob_real_add (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    ρ.real {false} + ρ.real {true} = 1 := by
  have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
  have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
  have hr := probReal_univ (μ := ρ)
  rwa [huniv, measureReal_union hdisj (measurableSet_singleton true)
    (measure_ne_top _ _) (measure_ne_top _ _)] at hr

private lemma variance_bool_eq (ρ : Measure Bool) [IsProbabilityMeasure ρ] (g : Bool → ℝ) :
    variance g ρ = ρ.real {true} * (1 - ρ.real {true}) * (g true - g false) ^ 2 := by
  have hlp : MemLp g 2 ρ := (memLp_top_of_fintype ρ g).mono_exponent le_top
  have hadd := bool_prob_real_add ρ
  rw [variance_eq_sub hlp,
    integral_fintype (μ := ρ) (f := g ^ 2) (hlp.integrable_sq),
    integral_fintype (μ := ρ) (f := g) (hlp.integrable one_le_two)]
  simp only [Fintype.sum_bool, Pi.pow_apply, smul_eq_mul]
  have hq : ρ.real {false} = 1 - ρ.real {true} := by linarith
  rw [hq]
  ring

private lemma evariance_bool_le_quarter (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (g : Bool → ℝ) :
    evariance g ρ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (g true - g false) ^ 2) := by
  have hlp : MemLp g 2 ρ := (memLp_top_of_fintype ρ g).mono_exponent le_top
  rw [← ofReal_variance hlp, variance_bool_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : ρ.real {true} * (1 - ρ.real {true}) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (ρ.real {true} - 1 / 2)]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-- **Efron–Stein inequality on the hypercube in `ℝ≥0∞`**: for any product probability measure
`Measure.pi ν` on `Fin n → Bool` and any observable `f : (Fin n → Bool) → ℝ`,
`2 * evariance f (Measure.pi ν) ≤ ∫⁻ x, ENNReal.ofReal (carreDuChamp (hypercubeGenerator n) f x)
∂(Measure.pi ν)`. -/
theorem two_mul_evariance_pi_le_lintegral_carreDuChamp_hypercube {n : ℕ}
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Fin n → Bool) → ℝ) :
    2 * evariance f (Measure.pi ν) ≤
      ∫⁻ x, ENNReal.ofReal (carreDuChamp (hypercubeGenerator n) f x) ∂(Measure.pi ν) := by
  have hes := TauCeti.Probability.efronStein ν Measurable.of_discrete
    ((memLp_top_of_fintype (Measure.pi ν) f).mono_exponent le_top)
  have hpt : ∀ i : Fin n, ∀ x : Fin n → Bool,
      2 * evariance (fun y ↦ f (Function.update x i y)) (ν i) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (f (flipCoord x i) - f x) ^ 2) := fun i x ↦ by
    have h1 := evariance_bool_le_quarter (ν i) (fun y ↦ f (Function.update x i y))
    have hsq : (f (Function.update x i true) - f (Function.update x i false)) ^ 2 =
        (f (flipCoord x i) - f x) ^ 2 := by
      rw [flipCoord_def]
      cases hx : x i
      · have hfalse : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
        rw [Bool.not_false, hfalse]
      · have htrue : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
        rw [Bool.not_true, htrue]; ring
    calc 2 * evariance (fun y ↦ f (Function.update x i y)) (ν i)
        ≤ 2 * ENNReal.ofReal ((1 / 4 : ℝ) *
            (f (Function.update x i true) - f (Function.update x i false)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (f (flipCoord x i) - f x) ^ 2) := by
          rw [hsq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  calc 2 * evariance f (Measure.pi ν)
      ≤ 2 * ∑ i : Fin n, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (ν i)
          ∂(Measure.pi ν) := mul_le_mul_of_nonneg_left hes zero_le
    _ = ∑ i : Fin n, ∫⁻ x, 2 * evariance (fun y ↦ f (Function.update x i y)) (ν i)
          ∂(Measure.pi ν) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (lintegral_const_mul 2 Measurable.of_discrete).symm
    _ ≤ ∑ i : Fin n, ∫⁻ x, ENNReal.ofReal ((1 / 2 : ℝ) * (f (flipCoord x i) - f x) ^ 2)
          ∂(Measure.pi ν) := Finset.sum_le_sum fun i _ ↦ lintegral_mono (hpt i)
    _ = ∫⁻ x, (∑ i : Fin n,
            ENNReal.ofReal ((1 / 2 : ℝ) * (f (flipCoord x i) - f x) ^ 2))
          ∂(Measure.pi ν) :=
        (lintegral_finsetSum Finset.univ fun _ _ ↦ Measurable.of_discrete).symm
    _ = ∫⁻ x, ENNReal.ofReal (carreDuChamp (hypercubeGenerator n) f x) ∂(Measure.pi ν) := by
        refine lintegral_congr fun x ↦ ?_
        rw [carreDuChamp_hypercubeGenerator, Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]

/-- **Efron–Stein inequality on the hypercube** (Example 1, line 241): for any product probability
measure `Measure.pi ν` on `Fin n → Bool` and any observable `f : (Fin n → Bool) → ℝ`,
`variance f (Measure.pi ν) ≤ (1 / 2) * ∫ x, carreDuChamp (hypercubeGenerator n) f x
∂(Measure.pi ν)`. -/
theorem variance_pi_le_half_integral_carreDuChamp_hypercube {n : ℕ}
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Fin n → Bool) → ℝ) :
    variance f (Measure.pi ν) ≤
      (1 / 2 : ℝ) * ∫ x, carreDuChamp (hypercubeGenerator n) f x ∂(Measure.pi ν) := by
  have hlp : MemLp f 2 (Measure.pi ν) := (memLp_top_of_fintype _ f).mono_exponent le_top
  have hΓ_int : Integrable (carreDuChamp (hypercubeGenerator n) f) (Measure.pi ν) :=
    (memLp_top_of_fintype _ _).integrable le_top
  have hΓ_nn : 0 ≤ᵐ[Measure.pi ν] carreDuChamp (hypercubeGenerator n) f :=
    Eventually.of_forall fun x ↦ by
      rw [carreDuChamp_hypercubeGenerator]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle := two_mul_evariance_pi_le_lintegral_carreDuChamp_hypercube ν f
  rw [← ofReal_variance hlp, ← ofReal_integral_eq_lintegral_ofReal hΓ_int hΓ_nn,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hΓ_nn)).mp hle
  linarith

/-- Every product probability measure on `Fin n → Bool` has Poincaré constant at least `2` for
`hypercubeGenerator n`. -/
theorem two_le_poincareConst_hypercube_pi {n : ℕ}
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)] :
    (2 : ℝ≥0∞) ≤ poincareConst (hypercubeGenerator n) ⊤ (Measure.pi ν) :=
  le_poincareConst_iff.mpr fun f _ ↦ two_mul_evariance_pi_le_lintegral_carreDuChamp_hypercube ν f

/-- Started from any product probability measure `Measure.pi ν` on `Fin n → Bool`, the hypercube
walk has local Poincaré constant $\gamma_\star \ge 2$. -/
theorem two_le_localPoincareConst_hypercube_pi {n : ℕ}
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)] :
    (2 : ℝ≥0∞) ≤
      localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ (Measure.pi ν) :=
  le_localPoincareConst_iff.mpr fun t _ ↦ by
    have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
    rw [comp_hypercubeSemigroup_pi]
    exact two_le_poincareConst_hypercube_pi _

/-- Started from any deterministic state `x₀ : Fin n → Bool`, the hypercube walk has local
Poincaré constant $\gamma_\star \ge 2$. -/
theorem two_le_localPoincareConst_hypercube_dirac {n : ℕ} (x₀ : Fin n → Bool) :
    (2 : ℝ≥0∞) ≤
      localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ (Measure.dirac x₀) :=
  le_localPoincareConst_iff.mpr fun t _ ↦ by
    have : IsMarkovKernel (boolFlipSemigroup t) := isMarkovKernel_boolFlipSemigroup_all t
    rw [comp_hypercubeSemigroup_dirac]
    exact two_le_poincareConst_hypercube_pi _

private lemma carreDuChamp_firstCoord_eq_half {n : ℕ} (hn : 1 ≤ n) :
    let f₀ : (Fin n → Bool) → ℝ := fun x ↦ if x ⟨0, hn⟩ then 1 else 0
    ∀ x : Fin n → Bool, carreDuChamp (hypercubeGenerator n) f₀ x = 1 / 2 := by
  intro f₀ x
  let i₀ : Fin n := ⟨0, hn⟩
  rw [carreDuChamp_hypercubeGenerator, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : (f₀ (flipCoord x i₀) - f₀ x) ^ 2 = 1 := by
    dsimp only [f₀]
    rw [flipCoord_same]
    cases x i₀ <;> norm_num
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (f₀ (flipCoord x i) - f₀ x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : i₀ ≠ i := (Finset.mem_erase.mp hi).1.symm
      dsimp only [f₀]
      rw [flipCoord_of_ne hne, sub_self]; norm_num
  rw [h0, hrest]; ring

private lemma variance_firstCoord_hypercubeUniform {n : ℕ} (hn : 1 ≤ n) :
    variance (fun x : Fin n → Bool ↦ if x ⟨0, hn⟩ then (1 : ℝ) else 0) (hypercubeUniform n) =
      1 / 4 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmp : MeasurePreserving (Function.eval i₀) (hypercubeUniform n) boolUniformMeasure := by
    rw [hypercubeUniform_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ boolUniformMeasure) i₀
  have hmean : (∫ x, g (x i₀) ∂(hypercubeUniform n)) = ∫ b, g b ∂boolUniformMeasure := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i₀).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hsq : (∫ x, (g (x i₀)) ^ 2 ∂(hypercubeUniform n)) = ∫ b, (g b) ^ 2 ∂boolUniformMeasure := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i₀).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hlp_cube : MemLp (fun x : Fin n → Bool ↦ g (x i₀)) 2 (hypercubeUniform n) :=
    (memLp_top_of_fintype _ _).mono_exponent le_top
  have hlp_bool : MemLp g 2 boolUniformMeasure := (memLp_top_of_fintype _ _).mono_exponent le_top
  have hvar_eq : variance (fun x : Fin n → Bool ↦ g (x i₀)) (hypercubeUniform n) =
      variance g boolUniformMeasure := by
    rw [variance_eq_sub hlp_cube, variance_eq_sub hlp_bool]
    exact congrArg₂ Sub.sub hsq (congrArg (· ^ 2) hmean)
  rw [hvar_eq, variance_bool_eq]
  have hp : boolUniformMeasure.real {true} = 1 / 2 := by
    rw [measureReal_def, boolUniformMeasure_singleton]; norm_num
  rw [hp]
  norm_num [g]

/-- For $1 \le n$, the stationary Poincaré constant of the hypercube random walk equals $2$. -/
theorem poincareConst_hypercubeUniform {n : ℕ} (hn : 1 ≤ n) :
    poincareConst (hypercubeGenerator n) ⊤ (hypercubeUniform n) = 2 := by
  refine le_antisymm ?_ (by rw [hypercubeUniform_def]; exact two_le_poincareConst_hypercube_pi _)
  let f₀ : (Fin n → Bool) → ℝ := fun x ↦ if x ⟨0, hn⟩ then 1 else 0
  have hlp : MemLp f₀ 2 (hypercubeUniform n) := (memLp_top_of_fintype _ f₀).mono_exponent le_top
  have hle := poincareConst_mul_evariance_le (hypercubeGenerator n) ⊤ (hypercubeUniform n)
    (f := f₀) Algebra.mem_top
  rw [← ofReal_variance hlp, variance_firstCoord_hypercubeUniform hn] at hle
  have hΓ_eq : (fun x ↦ ENNReal.ofReal (carreDuChamp (hypercubeGenerator n) f₀ x)) =
      fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) :=
    funext fun x ↦ by rw [carreDuChamp_firstCoord_eq_half hn x]
  rw [hΓ_eq, lintegral_const, measure_univ, mul_one] at hle
  have h4 : ENNReal.ofReal (1 / 4 : ℝ) = (4 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [h4, h2] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (zero_le : 0 ≤ (4 : ℝ≥0∞))
  rwa [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
    show (2 : ℝ≥0∞)⁻¹ * 4 = 2 by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]] at hmul

/-- For $1 \le n$ and any initial probability measure `μ₀` on `Fin n → Bool`, total-variation
ergodicity implies `localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ μ₀ ≤ 2`. -/
theorem localPoincareConst_le_two_hypercube {n : ℕ} (hn : 1 ≤ n)
    (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀] :
    localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ μ₀ ≤ 2 := by
  let f₀ : (Fin n → Bool) → ℝ := fun x ↦ if x ⟨0, hn⟩ then 1 else 0
  have hint_tend : ∀ g : (Fin n → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
      Tendsto (fun t ↦ ∫ x, g x ∂((hypercubeSemigroup n t) ∘ₘ μ₀)) atTop
        (𝓝 (∫ x, g x ∂(hypercubeUniform n))) := fun g hg ↦ by
    have htv := (tendsto_probTvDist_hypercubeSemigroup n μ₀).const_mul (2 * 1)
    rw [mul_zero] at htv
    have hdiff : Tendsto (fun t ↦ |∫ x, g x ∂((hypercubeSemigroup n t) ∘ₘ μ₀) -
        ∫ x, g x ∂(hypercubeUniform n)|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htv
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun t ↦ abs_integral_sub_integral_le_two_mul_probTvDist _ _
          Measurable.of_discrete zero_le_one (Eventually.of_forall hg) (Eventually.of_forall hg))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)
  have hf₀_bd : ∀ x, |f₀ x| ≤ 1 := fun x ↦ by dsimp only [f₀]; split_ifs <;> norm_num
  have hf₀2_bd : ∀ x, |(f₀ x) ^ 2| ≤ 1 := fun x ↦ by dsimp only [f₀]; split_ifs <;> norm_num
  have hvar_tend : Tendsto (fun t ↦ variance f₀ ((hypercubeSemigroup n t) ∘ₘ μ₀)) atTop
      (𝓝 (1 / 4 : ℝ)) := by
    have hsub := (hint_tend (fun x ↦ (f₀ x) ^ 2) hf₀2_bd).sub ((hint_tend f₀ hf₀_bd).pow 2)
    have hπ_var : (∫ x, f₀ x ^ 2 ∂(hypercubeUniform n)) -
        (∫ x, f₀ x ∂(hypercubeUniform n)) ^ 2 = 1 / 4 := by
      have hv := variance_eq_sub ((memLp_top_of_fintype _ f₀).mono_exponent le_top)
        (μ := hypercubeUniform n)
      rw [variance_firstCoord_hypercubeUniform hn] at hv
      exact hv.symm
    rw [hπ_var] at hsub
    exact hsub.congr fun t ↦
      (variance_eq_sub ((memLp_top_of_fintype _ f₀).mono_exponent le_top)).symm
  have hineq : ∀ᶠ t in atTop,
      localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ μ₀ *
        ENNReal.ofReal (variance f₀ ((hypercubeSemigroup n t) ∘ₘ μ₀)) ≤
          ENNReal.ofReal (1 / 2 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hle := localPoincareConst_mul_evariance_le (hypercubeSemigroup n) (hypercubeGenerator n) ⊤
      μ₀ (f := f₀) Algebra.mem_top ht
    rw [← ofReal_variance ((memLp_top_of_fintype _ f₀).mono_exponent le_top)] at hle
    have hΓ_eq : (fun x ↦ ENNReal.ofReal (carreDuChamp (hypercubeGenerator n) f₀ x)) =
        fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) :=
      funext fun x ↦ by rw [carreDuChamp_firstCoord_eq_half hn x]
    rwa [hΓ_eq, lintegral_const, measure_univ, mul_one] at hle
  have hne_top : localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ μ₀ ≠ ⊤ := by
    intro htop
    obtain ⟨t, ht_var, ht_ineq⟩ :=
      ((hvar_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4))).and hineq).exists
    have ht_pos : 0 < ENNReal.ofReal (variance f₀ ((hypercubeSemigroup n t) ∘ₘ μ₀)) :=
      ENNReal.ofReal_pos.mpr (by linarith : 0 < variance f₀ ((hypercubeSemigroup n t) ∘ₘ μ₀))
    rw [htop, ENNReal.top_mul ht_pos.ne'] at ht_ineq
    exact ENNReal.ofReal_ne_top (top_unique ht_ineq)
  have hlim_lhs : Tendsto (fun t ↦
      localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ μ₀ *
        ENNReal.ofReal (variance f₀ ((hypercubeSemigroup n t) ∘ₘ μ₀))) atTop
      (𝓝 (localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ μ₀ *
        ENNReal.ofReal (1 / 4 : ℝ))) :=
    ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hvar_tend)
      (Or.inr hne_top)
  have hlim_le := le_of_tendsto hlim_lhs hineq
  have h4 : ENNReal.ofReal (1 / 4 : ℝ) = (4 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [h4, h2] at hlim_le
  have hmul := mul_le_mul_of_nonneg_right hlim_le (zero_le : 0 ≤ (4 : ℝ≥0∞))
  rwa [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
    show (2 : ℝ≥0∞)⁻¹ * 4 = 2 by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]] at hmul

/-- For $1 \le n$ and any product probability measure `Measure.pi ν` on `Fin n → Bool`, the local
Poincaré constant of the hypercube random walk equals $2$ (Example 1, line 245). -/
theorem localPoincareConst_hypercube_pi {n : ℕ} (hn : 1 ≤ n)
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)] :
    localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ (Measure.pi ν) = 2 :=
  le_antisymm (localPoincareConst_le_two_hypercube hn _) (two_le_localPoincareConst_hypercube_pi ν)

/-- For $1 \le n$ and any deterministic initial state `x₀ : Fin n → Bool`, the local Poincaré
constant of the hypercube random walk equals $2$ ($\gamma_\star = \gamma = 2$, line 245). -/
theorem localPoincareConst_hypercube_dirac {n : ℕ} (hn : 1 ≤ n) (x₀ : Fin n → Bool) :
    localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤ (Measure.dirac x₀) = 2 :=
  le_antisymm (localPoincareConst_le_two_hypercube hn _)
    (two_le_localPoincareConst_hypercube_dirac x₀)

end EfronSteinAndPoincare

end Papers.arxiv_2607_05345

end

