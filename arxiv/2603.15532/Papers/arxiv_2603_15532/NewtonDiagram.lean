module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2603_15532.PuiseuxApprox
import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Newton Diagrams, Polygons Relative to an Arc, and Algorithm 2.1

Formalizes the geometric and algebraic foundations of Subsection 2.1
(`\label{subsection-key-lemmas}`) of Phi-Dung Hoang and Hong-Duc Nguyen,
*On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`):

1. **Mini-regularity in $x$ and bivariate Taylor expansion**: `IsMiniRegularInX`,
   `taylorCoeff2D`, formal Puiseux substitution `substPuiseux` ($f(\phi(y), y)$), and shifted
   expansion $M(X, Y) = f(X + \phi(Y), Y) = \sum c_{k, r} X^k Y^r$.
2. **Newton diagram, polyhedron, polygon, edge slope, and edge polynomial**:
   `newtonDiagram`, `newtonPolyhedron`
   ($\Gamma_+(M) = \mathrm{conv}(\Gamma(M)) + \mathbb{R}_{\ge 0}^2$),
   `newtonPolygon` ($\mathbb{P}(f, \phi) = \partial \Gamma_+(M)$), `newtonEdgeSlope`
   ($\tan \theta_{E_1}$), and `newtonEdgePoly` ($\mathcal{E}_{E_1}$).
3. **Algorithm 2.1 (The sliding)**: `slidingStep` and `IsSlidingSequence`.

## Main declarations

* `Papers.«arxiv-2603.15532».IsMiniRegularInX`, `Papers.«arxiv-2603.15532».taylorCoeff2D`
* `Papers.«arxiv-2603.15532».shiftSeries`, `Papers.«arxiv-2603.15532».substPuiseux`
* `Papers.«arxiv-2603.15532».newtonDiagram`, `Papers.«arxiv-2603.15532».newtonPolyhedron`,
  `Papers.«arxiv-2603.15532».newtonPolygon`, `Papers.«arxiv-2603.15532».newtonEdgeSlope`,
  `Papers.«arxiv-2603.15532».newtonEdgePoly`
* `Papers.«arxiv-2603.15532».slidingStep`, `Papers.«arxiv-2603.15532».IsSlidingSequence`,
  `Papers.«arxiv-2603.15532».exists_nonzero_root_newtonEdgePoly`

## Source correspondence

* `Separation_Loj_8.tex`, Subsection `\label{subsection-key-lemmas}`
  (lines 117–160):
  - Mini-regularity in $x$: `IsMiniRegularInX`.
  - Newton polyhedron and polygon relative to $\phi$: `newtonDiagram`, `newtonPolyhedron`,
    `newtonPolygon`, `newtonEdgeSlope`, `newtonEdgePoly`.
  - Algorithm 2.1 (`The sliding`): `slidingStep`, `IsSlidingSequence`.
-/

@[expose] public section

open Filter HahnSeries Metric Set Topology
open scoped Pointwise Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Euclidean Geometry, Mini-Regularity, and Bivariate Taylor Coefficients -/

/-- Embed `(x, y) : ℝ × ℝ` into the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidPt (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.1, p.2]

/-- Euclidean distance from `p : ℝ × ℝ` to `X : Set (ℝ × ℝ)`, defined as `1` when `X = ∅`
(matching `Separation_Loj_8.tex`, line 103). -/
noncomputable def setDist (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) : ℝ := by
  classical
  exact if X = ∅ then 1 else Metric.infDist (euclidPt p) (euclidPt '' X)

/-- Zero locus $V_f = \{(x, y) \in \mathbb{R}^2 \mid f(x, y) = 0\}$. -/
def zeroLocus2D (f : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | f p.1 p.2 = 0}

/-- The `(i, j)`-Taylor coefficient $\frac{1}{i! j!} \frac{\partial^{i+j} f}{\partial x^i
\partial y^j}(0, 0)$ of $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ at $(0, 0)$. -/
noncomputable def taylorCoeff2D (f : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  iteratedDeriv i (fun x ↦ iteratedDeriv j (fun y ↦ f x y) 0) 0 /
    ((i.factorial : ℝ) * (j.factorial : ℝ))

/-- Defining equation of `taylorCoeff2D`. -/
theorem taylorCoeff2D_def (f : ℝ → ℝ → ℝ) (i j : ℕ) :
    taylorCoeff2D f i j =
      iteratedDeriv i (fun x ↦ iteratedDeriv j (fun y ↦ f x y) 0) 0 /
        ((i.factorial : ℝ) * (j.factorial : ℝ)) := rfl

/-- The `(0, 0)`-Taylor coefficient of $f$ at $(0, 0)$ is $f(0, 0)$. -/
@[simp]
theorem taylorCoeff2D_zero_zero (f : ℝ → ℝ → ℝ) : taylorCoeff2D f 0 0 = f 0 0 := by
  simp [taylorCoeff2D]

/-- A bivariate real analytic function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is
*mini-regular in $x$ of order $m$* at $(0, 0)$ if $f(x, y) = f_m(x, y) + f_{m+1}(x, y) + \cdots$
with $f_m(1, 0) \ne 0$ (all Taylor coefficients of degree $< m$ vanish and $a_{m, 0} \ne 0$). -/
def IsMiniRegularInX (f : ℝ → ℝ → ℝ) (m : ℕ) : Prop :=
  AnalyticAt ℝ (Function.uncurry f) (0, 0) ∧
    (∀ i j : ℕ, i + j < m → taylorCoeff2D f i j = 0) ∧
    taylorCoeff2D f m 0 ≠ 0

/-- Defining characterization of `IsMiniRegularInX`. -/
theorem isMiniRegularInX_def (f : ℝ → ℝ → ℝ) (m : ℕ) :
    IsMiniRegularInX f m ↔
      AnalyticAt ℝ (Function.uncurry f) (0, 0) ∧
        (∀ i j : ℕ, i + j < m → taylorCoeff2D f i j = 0) ∧
        taylorCoeff2D f m 0 ≠ 0 := Iff.rfl

/-- If $f(0, 0) = 0$ and $f$ is mini-regular in $x$ of order $m$, then $1 \le m$. -/
theorem IsMiniRegularInX.one_le_order {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) : 1 ≤ m := by
  by_contra hm0
  push Not at hm0
  have hm : m = 0 := Nat.lt_one_iff.mp hm0
  subst hm
  exact hf.2.2 (by simpa using hf0)

/-! ### 2. Puiseux Substitution $f(\phi(y), y)$ and Shifted Expansion $f(X + \phi(Y), Y)$ -/

/-- If the $q$-coefficient of $\phi$ is nonzero, then $\mathrm{ord}\,\phi \le q$. -/
theorem puiseuxOrder_le_of_coeff_ne_zero {ϕ : PuiseuxSeries} {q : ℚ}
    (hq : puiseuxCoeff ϕ q ≠ 0) : puiseuxOrder ϕ ≤ (q : WithTop ℚ) := by
  by_contra hlt
  push Not at hlt
  exact hq ((coe_lt_puiseuxOrder_iff.mp hlt) q le_rfl)

/-- The indeterminate $y = t^1$ in `PuiseuxSeries`. -/
noncomputable def puiseuxY : PuiseuxSeries :=
  TauCeti.puiseuxField.single ℂ 1 1

private theorem one_eq_single_zero_one :
    (1 : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 1 := by
  ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]

@[simp]
theorem puiseuxOrder_puiseuxY : puiseuxOrder puiseuxY = (1 : ℚ) :=
  puiseuxOrder_single 1 one_ne_zero

theorem isRealPuiseux_puiseuxY : IsRealPuiseux puiseuxY := by
  simpa [puiseuxY] using isRealPuiseux_single_ofReal 1 1

/-- Order of product of Puiseux series. -/
theorem puiseuxOrder_mul (ϕ ψ : PuiseuxSeries) :
    puiseuxOrder (ϕ * ψ) = puiseuxOrder ϕ + puiseuxOrder ψ := by
  rw [puiseuxOrder_def, AddValuation.map_mul, ← puiseuxOrder_def, ← puiseuxOrder_def]

/-- Order of power of a Puiseux series. -/
theorem puiseuxOrder_pow (ϕ : PuiseuxSeries) (n : ℕ) :
    puiseuxOrder (ϕ ^ n) = (n : ℕ) • puiseuxOrder ϕ := by
  rw [puiseuxOrder_def, AddValuation.map_pow, ← puiseuxOrder_def]

/-- Order of sum of Puiseux series is at least the minimum of their orders. -/
theorem min_le_puiseuxOrder_add (ϕ ψ : PuiseuxSeries) :
    min (puiseuxOrder ϕ) (puiseuxOrder ψ) ≤ puiseuxOrder (ϕ + ψ) :=
  AddValuation.map_add (TauCeti.puiseuxField.addVal ℂ) ϕ ψ

/-- Ultrametric equality: if `puiseuxOrder ϕ < puiseuxOrder ψ`, then `ord (ϕ + ψ) = ord ϕ`. -/
theorem puiseuxOrder_add_eq_left {ϕ ψ : PuiseuxSeries}
    (hlt : puiseuxOrder ϕ < puiseuxOrder ψ) :
    puiseuxOrder (ϕ + ψ) = puiseuxOrder ϕ := by
  have hne : ϕ ≠ 0 := by
    intro h0; subst h0; simp at hlt
  obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe hne
  rw [hq] at hlt ⊢
  obtain ⟨hcq, hltq⟩ := puiseuxOrder_eq_coe_iff.mp hq
  rw [puiseuxOrder_eq_coe_iff]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have hψq : puiseuxCoeff ψ q = 0 := (coe_lt_puiseuxOrder_iff.mp hlt) q le_rfl
    simp [hcq, hψq]
  · have hψr : puiseuxCoeff ψ r = 0 :=
      (coe_lt_puiseuxOrder_iff.mp hlt) r hr.le
    simp [hltq r hr, hψr]

/-- A positive common denominator `N : ℕ+` for the exponents in `ϕ.support`. -/
noncomputable def puiseuxCommonDen (ϕ : PuiseuxSeries) : ℕ+ :=
  Classical.choose (TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp ϕ.2)

theorem puiseuxCommonDen_spec (ϕ : PuiseuxSeries) :
    ∀ q ∈ (ϕ : HahnSeries ℚ ℂ).support, q.den ∣ (puiseuxCommonDen ϕ : ℕ) :=
  Classical.choose_spec (TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp ϕ.2)

/-- Lower bound on `puiseuxOrder (ϕ ^ i * puiseuxY ^ j)` when `(0 : WithTop ℚ) < puiseuxOrder ϕ`. -/
theorem le_puiseuxOrder_pow_mul_puiseuxY_pow {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (i j : ℕ) :
    ((((i + j : ℕ) : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) ≤
      puiseuxOrder (ϕ ^ i * puiseuxY ^ j) := by
  have h1 : (((1 : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) ≤ puiseuxOrder ϕ := by
    by_cases h0 : ϕ = 0
    · simp [h0]
    · obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe h0
      rw [hq, WithTop.coe_le_coe]
      have hqpos : 0 < q := WithTop.coe_lt_coe.mp (hq ▸ hϕ)
      have hqsupp : q ∈ (ϕ : HahnSeries ℚ ℂ).support := by
        rw [HahnSeries.mem_support]
        exact (puiseuxOrder_eq_coe_iff.mp hq).1
      obtain ⟨m, hm⟩ := puiseuxCommonDen_spec ϕ q hqsupp
      have hmpos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hmp
        · exact absurd hm (puiseuxCommonDen ϕ).ne_zero
        · exact hmp
      have hqnum : (1 : ℚ) ≤ (q.num : ℚ) := by
        have : (0 : ℤ) < q.num := Rat.num_pos.mpr hqpos
        exact_mod_cast this
      have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
      have hm_ge : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmpos
      have hN_eq : ((puiseuxCommonDen ϕ : ℕ) : ℚ) = (q.den : ℚ) * (m : ℚ) := by
        exact_mod_cast hm
      rw [hN_eq, div_le_iff₀ (mul_pos hden_pos (by linarith))]
      calc (1 : ℚ) ≤ (q.num : ℚ) * 1 := by linarith
        _ ≤ (q.num : ℚ) * (m : ℚ) := mul_le_mul_of_nonneg_left hm_ge (by linarith)
        _ = ((q.num : ℚ) / (q.den : ℚ)) * ((q.den : ℚ) * (m : ℚ)) := by
            field_simp [hden_pos.ne']
        _ = q * ((q.den : ℚ) * (m : ℚ)) := by rw [Rat.num_div_den]
  have h1' : (((i : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) ≤ puiseuxOrder (ϕ ^ i) := by
    rw [puiseuxOrder_pow]
    calc (((i : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ)
        = (i : ℕ) • (((1 : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) := by
          rw [← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]; ring
      _ ≤ (i : ℕ) • puiseuxOrder ϕ := nsmul_le_nsmul_right h1 i
  have h2' : (((j : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) ≤
      puiseuxOrder (puiseuxY ^ j) := by
    rw [puiseuxOrder_pow, puiseuxOrder_puiseuxY, ← WithTop.coe_nsmul, WithTop.coe_le_coe,
      nsmul_eq_mul]
    have hN : (1 : ℚ) ≤ ((puiseuxCommonDen ϕ : ℕ) : ℚ) := by
      exact_mod_cast (puiseuxCommonDen ϕ).pos
    calc (j : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ) ≤ (j : ℚ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg j) zero_lt_one hN
      _ = (j : ℚ) * 1 := by ring
  rw [puiseuxOrder_mul]
  calc ((((i + j : ℕ) : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ)
      = (((i : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) +
          (((j : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) : WithTop ℚ) := by
        rw [← WithTop.coe_add]
        congr 1; push_cast; ring
    _ ≤ puiseuxOrder (ϕ ^ i) + puiseuxOrder (puiseuxY ^ j) := add_le_add h1' h2'

/-- Truncation bound for `puiseuxCoeff (ϕ ^ i * puiseuxY ^ j) q` when `0 < ord ϕ`. -/
noncomputable def substTruncationBound (ϕ : PuiseuxSeries) (q : ℚ) : ℕ :=
  Int.toNat (⌈q * ((puiseuxCommonDen ϕ : ℕ) : ℚ)⌉)

/-- Defining equation of `substTruncationBound`. -/
theorem substTruncationBound_def (ϕ : PuiseuxSeries) (q : ℚ) :
    substTruncationBound ϕ q = Int.toNat (⌈q * ((puiseuxCommonDen ϕ : ℕ) : ℚ)⌉) := rfl

theorem puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) {i j : ℕ} {q : ℚ}
    (hij : substTruncationBound ϕ q < i + j) :
    puiseuxCoeff (ϕ ^ i * puiseuxY ^ j) q = 0 := by
  apply (coe_le_puiseuxOrder_iff.mp (le_puiseuxOrder_pow_mul_puiseuxY_pow hϕ i j)) q
  have hN : (0 : ℚ) < ((puiseuxCommonDen ϕ : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (puiseuxCommonDen ϕ).pos
  rw [lt_div_iff₀ hN]
  have hceil : ⌈q * ((puiseuxCommonDen ϕ : ℕ) : ℚ)⌉ < ((i + j : ℕ) : ℤ) := by
    have : substTruncationBound ϕ q < i + j := hij
    unfold substTruncationBound at this
    omega
  have hlt : q * ((puiseuxCommonDen ϕ : ℕ) : ℚ) < ((i + j : ℕ) : ℚ) :=
    (Int.le_ceil _).trans_lt (by exact_mod_cast hceil)
  exact_mod_cast hlt

/-- Coefficient of $y^q$ in the $k$-th shifted Taylor series
$C_k(\phi)(Y) = \sum_{i \ge k} \binom{i}{k} \left(\sum_{j \ge 0} a_{i, j} Y^j\right)
\phi(Y)^{i - k}$ of $f(X + \phi(Y), Y)$. -/
noncomputable def shiftCoeffAt (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) (q : ℚ) : ℂ :=
  let B := substTruncationBound ϕ q
  ∑ i ∈ Finset.Icc k (k + B), ∑ j ∈ Finset.range (B + 1),
    ((Nat.choose i k : ℂ) * (taylorCoeff2D f i j : ℂ)) *
      puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q

/-- Defining equation of `shiftCoeffAt`. -/
theorem shiftCoeffAt_def (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) (q : ℚ) :
    shiftCoeffAt f ϕ k q =
      let B := substTruncationBound ϕ q
      ∑ i ∈ Finset.Icc k (k + B), ∑ j ∈ Finset.range (B + 1),
        ((Nat.choose i k : ℂ) * (taylorCoeff2D f i j : ℂ)) *
          puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q := rfl

private theorem pow_phi_mul_Y_den_dvd {ϕ : PuiseuxSeries} (a b : ℕ) {q : ℚ}
    (hq : ((ϕ ^ a * puiseuxY ^ b : PuiseuxSeries) : HahnSeries ℚ ℂ).coeff q ≠ 0) :
    q.den ∣ (puiseuxCommonDen ϕ : ℕ) := by
  let N := puiseuxCommonDen ϕ
  have hϕ_mem : ϕ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ N).range :=
    TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mpr
      ((LaurentSeries.mem_range_ramifiedEmbedding_iff N).mpr (puiseuxCommonDen_spec ϕ))
  have hY_mem : puiseuxY ∈ (TauCeti.puiseuxField.levelEmbedding ℂ N).range := by
    refine TauCeti.puiseuxField.range_levelEmbedding_le_of_dvd (one_dvd N) ?_
    refine TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mpr
      ((LaurentSeries.mem_range_ramifiedEmbedding_iff 1).mpr fun r hr ↦ ?_)
    have hr1 : r = 1 := by
      rw [HahnSeries.mem_support] at hr
      simp only [puiseuxY, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single, ne_eq,
        ite_eq_right_iff, Classical.not_imp] at hr
      exact hr.1
    subst hr1; simp
  have hprod : ϕ ^ a * puiseuxY ^ b ∈ (TauCeti.puiseuxField.levelEmbedding ℂ N).range :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hϕ_mem a) (Subalgebra.pow_mem _ hY_mem b)
  exact ((LaurentSeries.mem_range_ramifiedEmbedding_iff N).mp
    (TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp hprod)) q
    ((HahnSeries.mem_support _ q).mpr hq)

/-- The Puiseux series $C_k(\phi)$ giving the coefficient of $X^k$ in
$M(X, Y) = f(X + \phi(Y), Y)$. -/
noncomputable def shiftSeries (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) : PuiseuxSeries where
  val :=
    { coeff := shiftCoeffAt f ϕ k
      isPWO_support' := by
        have hsub : Function.support (shiftCoeffAt f ϕ k) ⊆
            (fun m : ℕ ↦ (m : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) '' Set.univ := by
          intro q hq
          rw [Function.mem_support] at hq
          dsimp only [shiftCoeffAt] at hq
          have hex : ∃ i ∈ Finset.Icc k (k + substTruncationBound ϕ q),
              ∃ j ∈ Finset.range (substTruncationBound ϕ q + 1),
                puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hq
            exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
              simp [hall i hi j hj]
          obtain ⟨i, hi, j, hj, hne⟩ := hex
          have hqnn : 0 ≤ q := by
            by_contra hneg
            push Not at hneg
            have hB : substTruncationBound ϕ q = 0 := by
              unfold substTruncationBound
              have : q * ((puiseuxCommonDen ϕ : ℕ) : ℚ) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
              have hceil : ⌈q * ((puiseuxCommonDen ϕ : ℕ) : ℚ)⌉ ≤ 0 := Int.ceil_le.mpr (by simpa)
              omega
            have hi' : k ≤ i ∧ i ≤ k + 0 := Finset.mem_Icc.mp (hB ▸ hi)
            have hj' : j < 0 + 1 := Finset.mem_range.mp (hB ▸ hj)
            have hik0 : i - k = 0 := by omega
            have hj0 : j = 0 := by omega
            rw [hik0, hj0, pow_zero, pow_zero, mul_one, one_eq_single_zero_one,
              puiseuxCoeff_single] at hne
            split_ifs at hne with hq0
            · subst hq0; exact lt_irrefl _ hneg
            · exact hne rfl
          obtain ⟨d, hd⟩ := pow_phi_mul_Y_den_dvd (i - k) j hne
          have hm_nn : 0 ≤ q.num * (d : ℤ) :=
            mul_nonneg (Rat.num_nonneg.mpr hqnn) (Nat.cast_nonneg d)
          refine ⟨(q.num * (d : ℤ)).toNat, Set.mem_univ _, ?_⟩
          dsimp only
          have hcast : (((q.num * (d : ℤ)).toNat : ℕ) : ℚ) = (q.num : ℚ) * (d : ℚ) := by
            have : (((q.num * (d : ℤ)).toNat : ℕ) : ℤ) = q.num * (d : ℤ) :=
              Int.toNat_of_nonneg hm_nn
            exact_mod_cast this
          rw [hcast]
          have hN : ((puiseuxCommonDen ϕ : ℕ) : ℚ) = (q.den : ℚ) * (d : ℚ) := by
            exact_mod_cast hd
          have hd0 : (d : ℚ) ≠ 0 := by
            intro hd0
            rw [hd0, mul_zero] at hN
            exact (Nat.cast_ne_zero.mpr (puiseuxCommonDen ϕ).ne_zero) hN
          rw [hN, mul_div_mul_right _ _ hd0, Rat.num_div_den]
        have hwf : (Set.univ : Set ℕ).IsWF := wellFounded_lt.wellFoundedOn
        have hpwo :
            ((fun m : ℕ ↦ (m : ℚ) / ((puiseuxCommonDen ϕ : ℕ) : ℚ)) '' Set.univ).IsPWO := by
          refine Set.IsPWO.image_of_monotone hwf.isPWO ?_
          intro a b hab
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)
        exact hpwo.mono hsub }
  property := by
    refine TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨puiseuxCommonDen ϕ, fun q hq ↦ ?_⟩
    rw [HahnSeries.mem_support] at hq
    dsimp only [shiftCoeffAt] at hq
    have hex : ∃ i ∈ Finset.Icc k (k + substTruncationBound ϕ q),
        ∃ j ∈ Finset.range (substTruncationBound ϕ q + 1),
          puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq
      exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp [hall i hi j hj]
    obtain ⟨i, _, j, _, hne⟩ := hex
    exact pow_phi_mul_Y_den_dvd (i - k) j hne

@[simp]
theorem puiseuxCoeff_shiftSeries (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) (q : ℚ) :
    puiseuxCoeff (shiftSeries f ϕ k) q = shiftCoeffAt f ϕ k q := rfl

/-- Every `shiftSeries f ϕ k` has order at least `0`. -/
theorem zero_le_puiseuxOrder_shiftSeries (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) :
    (0 : WithTop ℚ) ≤ puiseuxOrder (shiftSeries f ϕ k) := by
  change ((0 : ℚ) : WithTop ℚ) ≤ puiseuxOrder (shiftSeries f ϕ k)
  rw [coe_le_puiseuxOrder_iff]
  intro r hr
  rw [puiseuxCoeff_shiftSeries, shiftCoeffAt]
  have hB : substTruncationBound ϕ r = 0 := by
    unfold substTruncationBound
    have : r * ((puiseuxCommonDen ϕ : ℕ) : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hr.le (Nat.cast_nonneg _)
    have hceil : ⌈r * ((puiseuxCommonDen ϕ : ℕ) : ℚ)⌉ ≤ 0 := Int.ceil_le.mpr (by simpa)
    omega
  rw [hB]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hi' : k ≤ i ∧ i ≤ k + 0 := Finset.mem_Icc.mp hi
  have hj' : j < 0 + 1 := Finset.mem_range.mp hj
  have hik0 : i - k = 0 := by omega
  have hj0 : j = 0 := by omega
  rw [hik0, hj0, pow_zero, pow_zero, mul_one, one_eq_single_zero_one, puiseuxCoeff_single]
  split_ifs with hr0
  · subst hr0; exact absurd rfl (ne_of_gt hr)
  · simp

private theorem isRealPuiseux_mul {A B : PuiseuxSeries}
    (hA : IsRealPuiseux A) (hB : IsRealPuiseux B) : IsRealPuiseux (A * B) := by
  intro r
  rw [puiseuxCoeff_def, Subalgebra.coe_mul, HahnSeries.coeff_mul, Complex.im_sum]
  apply Finset.sum_eq_zero; intro p _
  have h1 := hA p.1; have h2 := hB p.2
  simp only [puiseuxCoeff_def] at h1 h2
  rw [Complex.mul_im, h1, h2]; ring

private theorem isRealPuiseux_pow {A : PuiseuxSeries} (hA : IsRealPuiseux A) (n : ℕ) :
    IsRealPuiseux (A ^ n) := by
  induction n with
  | zero => intro r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact isRealPuiseux_mul ih hA

/-- `shiftSeries` preserves real Puiseux series. -/
theorem IsRealPuiseux.shiftSeries (f : ℝ → ℝ → ℝ) {ϕ : PuiseuxSeries}
    (hϕ : IsRealPuiseux ϕ) (k : ℕ) :
    IsRealPuiseux (shiftSeries f ϕ k) := by
  have hpow : ∀ a b : ℕ, IsRealPuiseux (ϕ ^ a * puiseuxY ^ b) := fun a b ↦
    isRealPuiseux_mul (isRealPuiseux_pow hϕ a) (isRealPuiseux_pow isRealPuiseux_puiseuxY b)
  intro q
  rw [puiseuxCoeff_shiftSeries, shiftCoeffAt, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hre : ((Nat.choose i k : ℂ) * (taylorCoeff2D f i j : ℂ)).im = 0 := by
    norm_cast
  have him := hpow (i - k) j q
  simp [hre, him]

/-- Substitution $f(\phi(y), y)$ of a Puiseux series $\phi$ into $f$, equal to
`shiftSeries f ϕ 0`. -/
noncomputable def substPuiseux (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) : PuiseuxSeries :=
  shiftSeries f ϕ 0

/-- Defining equation of `substPuiseux`. -/
theorem substPuiseux_def (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) :
    substPuiseux f ϕ = shiftSeries f ϕ 0 := rfl

/-- A Puiseux series $\phi$ is a *Newton–Puiseux root* of $f = 0$ if $\mathrm{ord}\,\phi > 0$ and
$f(\phi(y), y) = 0$. -/
def IsRootPuiseux (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) : Prop :=
  (0 : WithTop ℚ) < puiseuxOrder ϕ ∧ substPuiseux f ϕ = 0

/-- A *real Newton–Puiseux root* of $f = 0$ is a Newton–Puiseux root with real coefficients. -/
def IsRealRootPuiseux (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) : Prop :=
  IsRootPuiseux f ϕ ∧ IsRealPuiseux ϕ

/-- Stability of `shiftCoeffAt` under enlarging the truncation bound
`M ≥ substTruncationBound ϕ q`. -/
theorem shiftCoeffAt_eq_sum_of_le {f : ℝ → ℝ → ℝ} {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (k : ℕ) (q : ℚ) {M : ℕ}
    (hM : substTruncationBound ϕ q ≤ M) :
    shiftCoeffAt f ϕ k q =
      ∑ i ∈ Finset.Icc k (k + M), ∑ j ∈ Finset.range (M + 1),
        ((Nat.choose i k : ℂ) * (taylorCoeff2D f i j : ℂ)) *
          puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q := by
  unfold shiftCoeffAt
  symm
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.add_le_add_left hM k))]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hM 1)) fun j _ hjnot ↦ ?_
    have hjgt : substTruncationBound ϕ q < j := by
      simp only [Finset.mem_range] at hjnot; omega
    rw [puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ (by omega), mul_zero]
  · intro i hi hinot
    apply Finset.sum_eq_zero
    intro j _
    have higt : k + substTruncationBound ϕ q < i := by
      simp only [Finset.mem_Icc] at hi hinot; omega
    rw [puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ (by omega), mul_zero]

theorem puiseuxCoeff_mul_eq_zero_of_left_vanish {A B : PuiseuxSeries} {q : ℚ}
    (hB : (0 : WithTop ℚ) ≤ puiseuxOrder B) (hA : ∀ r ≤ q, puiseuxCoeff A r = 0) :
    puiseuxCoeff (A * B) q = 0 := by
  apply (coe_lt_puiseuxOrder_iff.mp _) q le_rfl
  rw [puiseuxOrder_mul]
  have hAlt : (q : WithTop ℚ) < puiseuxOrder A := coe_lt_puiseuxOrder_iff.mpr hA
  calc (q : WithTop ℚ) = (q : WithTop ℚ) + 0 := by simp
    _ < puiseuxOrder A + puiseuxOrder B := WithTop.add_lt_add_of_lt_of_le (by simp) hAlt hB

theorem puiseuxCoeff_mul_eq_zero_of_right_gt {A B : PuiseuxSeries} {q : ℚ}
    (hA : (0 : WithTop ℚ) ≤ puiseuxOrder A) (hB : (q : WithTop ℚ) < puiseuxOrder B) :
    puiseuxCoeff (A * B) q = 0 := by
  apply (coe_lt_puiseuxOrder_iff.mp _) q le_rfl
  rw [puiseuxOrder_mul]
  calc (q : WithTop ℚ) = 0 + (q : WithTop ℚ) := by simp
    _ < puiseuxOrder A + puiseuxOrder B := WithTop.add_lt_add_of_le_of_lt (by simp) hA hB

/-- **Shifted Taylor expansion identity**: for $\mathrm{ord}\,\phi > 0$, $\mathrm{ord}\,\Delta > 0$,
and $a \in \mathbb{N}$, the coefficient of $y^q$ in $C_a(\phi + \Delta)$ equals
$\sum_{k \le B} \binom{a+k}{a} \mathrm{puiseuxCoeff}(C_{a+k}(\phi) \Delta^k)\;q$. -/
theorem puiseuxCoeff_shiftSeries_add (f : ℝ → ℝ → ℝ) {ϕ Δ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (hΔ : (0 : WithTop ℚ) < puiseuxOrder Δ)
    (a : ℕ) (q : ℚ) :
    puiseuxCoeff (shiftSeries f (ϕ + Δ) a) q =
      ∑ k ∈ Finset.range (substTruncationBound Δ q + 1),
        (Nat.choose (a + k) a : ℂ) * puiseuxCoeff (shiftSeries f ϕ (a + k) * Δ ^ k) q := by
  let BΔ := substTruncationBound Δ q
  let Bsum := substTruncationBound (ϕ + Δ) q
  let Bϕ := substTruncationBound ϕ q
  let M := max (max BΔ Bsum) (Bϕ + BΔ)
  have hϕΔ : (0 : WithTop ℚ) < puiseuxOrder (ϕ + Δ) :=
    lt_of_lt_of_le (lt_min hϕ hΔ) (min_le_puiseuxOrder_add ϕ Δ)
  have hM_sum : substTruncationBound (ϕ + Δ) q ≤ M :=
    le_max_of_le_left (le_max_right BΔ Bsum)
  rw [puiseuxCoeff_shiftSeries, shiftCoeffAt_eq_sum_of_le hϕΔ a q hM_sum]
  have hsmul_coeff : ∀ (c : ℂ) (x : PuiseuxSeries) (r : ℚ),
      puiseuxCoeff (c • x) r = c * puiseuxCoeff x r := fun c x r ↦ by
    have h1 : (c • x : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 c * x := by
      have h1_eq : TauCeti.puiseuxField.single ℂ 0 (1 : ℂ) = 1 := by
        ext s; simp [puiseuxCoeff_def, HahnSeries.coeff_one]
      have hmul := TauCeti.puiseuxField.algebraMap_mul_single c 0 (1 : ℂ)
      rw [h1_eq, mul_one, mul_one] at hmul
      rw [Algebra.smul_def, hmul]
    rw [h1, puiseuxCoeff_def, puiseuxCoeff_def, IntermediateField.coe_mul,
      TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single_mul, sub_zero]
  have hbin : ∀ i ∈ Finset.Icc a (a + M), ∀ j ∈ Finset.range (M + 1),
      ((Nat.choose i a : ℂ) * (taylorCoeff2D f i j : ℂ)) *
        puiseuxCoeff ((ϕ + Δ) ^ (i - a) * puiseuxY ^ j) q =
      ∑ k ∈ Finset.range (M + 1),
        (if a + k ≤ i then
          ((Nat.choose (a + k) a : ℂ) * ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ))) *
            puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q else 0) := by
    intro i hi j _
    have hia_le : i - a ≤ M := by simp only [Finset.mem_Icc] at hi; omega
    have hpow : (ϕ + Δ) ^ (i - a) =
        ∑ k ∈ Finset.range (M + 1),
          if k ≤ i - a then (Nat.choose (i - a) k : ℂ) • (ϕ ^ (i - a - k) * Δ ^ k) else 0 := by
      rw [add_comm ϕ Δ, add_pow]
      have hsub : Finset.range (i - a + 1) ⊆ Finset.range (M + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≤ i - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hki, ↓reduceIte]
        rw [Algebra.smul_def, map_natCast]; ring
      · intro k _ hknot
        have hki : ¬ k ≤ i - a := by simp only [Finset.mem_range] at hknot; omega
        simp [hki]
    have hmul : (ϕ + Δ) ^ (i - a) * puiseuxY ^ j =
        ∑ k ∈ Finset.range (M + 1),
          if k ≤ i - a then
            (Nat.choose (i - a) k : ℂ) • ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k)
          else 0 := by
      rw [hpow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · rw [smul_mul_assoc, Nat.sub_sub]; congr 1; ring
      · simp
    have hcoeff : puiseuxCoeff ((ϕ + Δ) ^ (i - a) * puiseuxY ^ j) q =
        ∑ k ∈ Finset.range (M + 1),
          if k ≤ i - a then (Nat.choose (i - a) k : ℂ) *
            puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q else 0 := by
      rw [hmul, puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · exact hsmul_coeff _ _ q
      · simp
    rw [hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hai : a ≤ i := (Finset.mem_Icc.mp hi).1
    by_cases haki : a + k ≤ i
    · have hki : k ≤ i - a := by omega
      simp only [haki, hki, ↓reduceIte]
      have hchoose : Nat.choose i a * Nat.choose (i - a) k =
          Nat.choose (a + k) a * Nat.choose i (a + k) := by
        have h1 := Nat.choose_mul (n := i) (Nat.le_add_right a k)
        have h2 : a + k - a = k := Nat.add_sub_cancel_left a k
        rw [h2, Nat.mul_comm] at h1; exact h1.symm
      have hchoose_c : (Nat.choose i a : ℂ) * (Nat.choose (i - a) k : ℂ) =
          (Nat.choose (a + k) a : ℂ) * (Nat.choose i (a + k) : ℂ) := by exact_mod_cast hchoose
      calc ((Nat.choose i a : ℂ) * (taylorCoeff2D f i j : ℂ)) *
            ((Nat.choose (i - a) k : ℂ) *
              puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q)
          = ((Nat.choose i a : ℂ) * (Nat.choose (i - a) k : ℂ)) *
              (taylorCoeff2D f i j : ℂ) *
              puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q := by ring
        _ = ((Nat.choose (a + k) a : ℂ) *
              ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ))) *
              puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q := by
            rw [hchoose_c]; ring
    · have hki : ¬ k ≤ i - a := by omega
      simp [haki, hki]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hbin i hi j hj]
  have hcomm1 : (∑ i ∈ Finset.Icc a (a + M), ∑ j ∈ Finset.range (M + 1),
      ∑ k ∈ Finset.range (M + 1),
        if a + k ≤ i then
          ((Nat.choose (a + k) a : ℂ) * ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ))) *
            puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q else 0) =
      ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.Icc a (a + M), ∑ j ∈ Finset.range (M + 1),
        if a + k ≤ i then
          ((Nat.choose (a + k) a : ℂ) * ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ))) *
            puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q else 0 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hcomm1]
  have houter : (∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.Icc a (a + M),
      ∑ j ∈ Finset.range (M + 1),
        if a + k ≤ i then
          ((Nat.choose (a + k) a : ℂ) * ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ))) *
            puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q else 0) =
      ∑ k ∈ Finset.range (BΔ + 1), ∑ i ∈ Finset.Icc a (a + M),
        ∑ j ∈ Finset.range (M + 1),
          if a + k ≤ i then
            ((Nat.choose (a + k) a : ℂ) *
              ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ))) *
              puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q else 0 := by
    have hsub : Finset.range (BΔ + 1) ⊆ Finset.range (M + 1) :=
      Finset.range_mono (Nat.add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) 1)
    rw [← Finset.sum_subset hsub]
    intro k _ hknot
    have hkgt : BΔ < k := by simp only [Finset.mem_range] at hknot; omega
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    split_ifs with hki
    · have hΔk : (q : WithTop ℚ) < puiseuxOrder (Δ ^ k) := by
        have hle := le_puiseuxOrder_pow_mul_puiseuxY_pow hΔ k 0
        rw [pow_zero, mul_one, add_zero] at hle
        refine lt_of_lt_of_le ?_ hle
        rw [WithTop.coe_lt_coe]
        have hN : (0 : ℚ) < ((puiseuxCommonDen Δ : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (puiseuxCommonDen Δ).pos
        rw [lt_div_iff₀ hN]
        have hceil : ⌈q * ((puiseuxCommonDen Δ : ℕ) : ℚ)⌉ < (k : ℤ) := by
          unfold BΔ substTruncationBound at hkgt; omega
        exact_mod_cast (Int.le_ceil _).trans_lt (by exact_mod_cast hceil)
      have hA : (0 : WithTop ℚ) ≤ puiseuxOrder (ϕ ^ (i - (a + k)) * puiseuxY ^ j) := by
        refine le_trans ?_ (le_puiseuxOrder_pow_mul_puiseuxY_pow hϕ (i - (a + k)) j)
        change ((0 : ℚ) : WithTop ℚ) ≤ _
        rw [WithTop.coe_le_coe]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [puiseuxCoeff_mul_eq_zero_of_right_gt hA hΔk, mul_zero]
    · rfl
  rw [houter]
  have hB_mono : ∀ r ≤ q, substTruncationBound ϕ r ≤ Bϕ := by
    intro r hr
    unfold substTruncationBound Bϕ
    apply Int.toNat_le_toNat
    exact Int.ceil_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le_BΔ : k ≤ BΔ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkM : k ≤ M := hk_le_BΔ.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hΔk_nn : (0 : WithTop ℚ) ≤ puiseuxOrder (Δ ^ k) := by
    rw [puiseuxOrder_pow]
    exact nsmul_nonneg hΔ.le k
  have hshift_eq : puiseuxCoeff (shiftSeries f ϕ (a + k) * Δ ^ k) q =
      ∑ i ∈ Finset.Icc (a + k) (a + k + M), ∑ j ∈ Finset.range (M + 1),
        ((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ)) *
          puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q := by
    let S : PuiseuxSeries :=
      ∑ i ∈ Finset.Icc (a + k) (a + k + M), ∑ j ∈ Finset.range (M + 1),
        (((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ)) •
          (ϕ ^ (i - (a + k)) * puiseuxY ^ j))
    have hS : ∀ r ≤ q, puiseuxCoeff (shiftSeries f ϕ (a + k) - S) r = 0 := by
      intro r hr
      have hMr : substTruncationBound ϕ r ≤ M :=
        (hB_mono r hr).trans ((Nat.le_add_right Bϕ BΔ).trans (le_max_right _ _))
      rw [puiseuxCoeff_sub, sub_eq_zero, puiseuxCoeff_shiftSeries,
        shiftCoeffAt_eq_sum_of_le hϕ (a + k) r hMr]
      dsimp only [S]
      rw [puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (hsmul_coeff _ _ r).symm
    have hdiff0 : puiseuxCoeff ((shiftSeries f ϕ (a + k) - S) * Δ ^ k) q = 0 :=
      puiseuxCoeff_mul_eq_zero_of_left_vanish hΔk_nn hS
    rw [sub_mul, puiseuxCoeff_sub, sub_eq_zero] at hdiff0
    rw [hdiff0]
    dsimp only [S]
    rw [Finset.sum_mul, puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc]
    exact hsmul_coeff _ _ q
  rw [hshift_eq, Finset.mul_sum]
  have hIcc_split : ∑ i ∈ Finset.Icc (a + k) (a + k + M), ∑ j ∈ Finset.range (M + 1),
      (Nat.choose (a + k) a : ℂ) *
        (((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ)) *
          puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q) =
      ∑ i ∈ Finset.Icc (a + k) (a + M), ∑ j ∈ Finset.range (M + 1),
        (Nat.choose (a + k) a : ℂ) *
          (((Nat.choose i (a + k) : ℂ) * (taylorCoeff2D f i j : ℂ)) *
            puiseuxCoeff ((ϕ ^ (i - (a + k)) * puiseuxY ^ j) * Δ ^ k) q) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : a + M ≤ a + k + M))]
    intro i hi hinot
    have higt : a + M < i := by simp only [Finset.mem_Icc] at hi hinot; omega
    apply Finset.sum_eq_zero
    intro j _
    have hA : ∀ r ≤ q, puiseuxCoeff (ϕ ^ (i - (a + k)) * puiseuxY ^ j) r = 0 := by
      intro r hr
      apply puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ
      have hBr : substTruncationBound ϕ r ≤ Bϕ := hB_mono r hr
      have hM_ge : Bϕ + BΔ ≤ M := le_max_right _ _
      omega
    rw [puiseuxCoeff_mul_eq_zero_of_left_vanish hΔk_nn hA, mul_zero, mul_zero]
  simp_rw [Finset.mul_sum]
  rw [hIcc_split]
  have hsub_rng : Finset.Icc (a + k) (a + M) ⊆ Finset.Icc a (a + M) :=
    Finset.Icc_subset_Icc_left (Nat.le_add_right a k)
  rw [← Finset.sum_subset hsub_rng]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hki : a + k ≤ i := (Finset.mem_Icc.mp hi).1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hki, mul_assoc]
  · intro i hi hinot
    have hlt : ¬ a + k ≤ i := by
      simp only [Finset.mem_Icc] at hi hinot
      omega
    apply Finset.sum_eq_zero
    intro j _
    simp [hlt]

/-- **Taylor shift identity**: for $\mathrm{ord}\,\phi > 0$ and $\mathrm{ord}\,\Delta > 0$, the
coefficient of $y^q$ in $f(\phi(y) + \Delta(y), y)$ equals the finite Taylor expansion
$\sum_{k \le B} \mathrm{puiseuxCoeff}(C_k(\phi) \Delta^k)\;q$. -/
theorem puiseuxCoeff_substPuiseux_add (f : ℝ → ℝ → ℝ) {ϕ Δ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (hΔ : (0 : WithTop ℚ) < puiseuxOrder Δ) (q : ℚ) :
    puiseuxCoeff (substPuiseux f (ϕ + Δ)) q =
      ∑ k ∈ Finset.range (substTruncationBound Δ q + 1),
        puiseuxCoeff (shiftSeries f ϕ k * Δ ^ k) q := by
  simpa [substPuiseux_def] using puiseuxCoeff_shiftSeries_add f hϕ hΔ 0 q

/-! ### 3. Newton Diagram, Polygon, Edge Slope, Edge Polynomial, and Algorithm 2.1 -/

/-- The Newton dot coefficient $c_{k, r} \in \mathbb{C}$ of $M(X, Y) = f(X + \phi(Y), Y)$. -/
noncomputable def newtonDotCoeff (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) (r : ℚ) : ℂ :=
  puiseuxCoeff (shiftSeries f ϕ k) r

/-- Defining equation of `newtonDotCoeff`. -/
theorem newtonDotCoeff_def (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (k : ℕ) (r : ℚ) :
    newtonDotCoeff f ϕ k r = puiseuxCoeff (shiftSeries f ϕ k) r := rfl

/-- The **Newton diagram** of $f$ relative to $\phi$: the set of points $(k, r) \in \mathbb{R}^2$
with $k \in \mathbb{N}$, $r \in \mathbb{Q}$, and $c_{k, r} \ne 0$. -/
def newtonDiagram (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ (k : ℕ) (r : ℚ), p = ((k : ℝ), (r : ℝ)) ∧ newtonDotCoeff f ϕ k r ≠ 0}

/-- The positive-quadrant **Newton polyhedron** $\Gamma_+(M) := \mathrm{conv}(\Gamma(M)) +
\mathbb{R}_{\ge 0}^2$ of $f$ relative to $\phi$ (`Separation_Loj_8.tex`, lines 126–128). -/
noncomputable def newtonPolyhedron (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) : Set (ℝ × ℝ) :=
  convexHull ℝ (newtonDiagram f ϕ) + {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- The **Newton polygon** $\mathbb{P}(f, \phi)$: the boundary $\partial(\mathrm{conv}(\Gamma(M)) +
\mathbb{R}_{\ge 0}^2)$ of the Newton polyhedron of $f$ relative to $\phi$
(`Separation_Loj_8.tex`, lines 126–128). -/
noncomputable def newtonPolygon (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) : Set (ℝ × ℝ) :=
  frontier (newtonPolyhedron f ϕ)

/-- Finite candidate set of Newton dots `(k, r)` with $1 \le k \le m$ and $r \le h_1$ used to
determine the compact edge $E_1$ of $\mathbb{P}(f, \phi)$. -/
noncomputable def edgeCandidateFinset (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) (h₁ : ℚ) :
    Finset (ℕ × ℚ) :=
  ((Finset.Icc 1 m).biUnion fun k ↦
    (supportLtFinset (shiftSeries f ϕ k) (h₁ + 1)).image fun r ↦ (k, r)).filter
    fun p ↦ newtonDotCoeff f ϕ p.1 p.2 ≠ 0

/-- The tangent $\tan \theta_{E_1}$ of the angle of the compact edge $E_1$ of $\mathbb{P}(f, \phi)$
emanating from $(0, h_1)$ where $h_1 = \mathrm{ord}\,f(\phi(y), y)$. -/
noncomputable def newtonEdgeSlope (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) : ℚ := by
  classical
  exact match puiseuxOrder (substPuiseux f ϕ) with
  | ⊤ => 0
  | (h₁ : ℚ) =>
    let S := (Finset.Icc 1 m).biUnion fun k ↦
      ((supportLtFinset (shiftSeries f ϕ k) (h₁ + 1)).filter (fun r ↦ r ≤ h₁)).image
        fun r ↦ (h₁ - r) / (k : ℚ)
    if hS : S.Nonempty then S.max' hS else 0

/-- Defining equation of `newtonEdgeSlope`. -/
theorem newtonEdgeSlope_def (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) :
    newtonEdgeSlope f ϕ m = by
      classical
      exact match puiseuxOrder (substPuiseux f ϕ) with
      | ⊤ => 0
      | (h₁ : ℚ) =>
        let S := (Finset.Icc 1 m).biUnion fun k ↦
          ((supportLtFinset (shiftSeries f ϕ k) (h₁ + 1)).filter (fun r ↦ r ≤ h₁)).image
            fun r ↦ (h₁ - r) / (k : ℚ)
        if hS : S.Nonempty then S.max' hS else 0 := by
  classical
  rfl

/-- The edge polynomial $\mathcal{E}_{E_1}(z) = \sum_{(k, r) \in E_1} c_{k, r} z^k$ associated to
the compact edge $E_1$ of $\mathbb{P}(f, \phi)$. -/
noncomputable def newtonEdgePoly (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) : ℂ[X] :=
  match puiseuxOrder (substPuiseux f ϕ) with
  | ⊤ => 0
  | (h₁ : ℚ) =>
    let s := newtonEdgeSlope f ϕ m
    ∑ k ∈ Finset.range (m + 1),
      Polynomial.monomial k (newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * s))

/-- Defining equation of `newtonEdgePoly`. -/
theorem newtonEdgePoly_def (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) :
    newtonEdgePoly f ϕ m =
      match puiseuxOrder (substPuiseux f ϕ) with
      | ⊤ => 0
      | (h₁ : ℚ) =>
        let s := newtonEdgeSlope f ϕ m
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.monomial k (newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * s)) := rfl

/-- **Algorithm 2.1 (Step 2)**: one sliding step $\phi \mapsto \phi + c y^{\tan \theta_{E_1}}$. -/
noncomputable def slidingStep (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) (c : ℂ) :
    PuiseuxSeries :=
  ϕ + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f ϕ m) c

/-- Defining equation of `slidingStep`. -/
theorem slidingStep_def (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) (m : ℕ) (c : ℂ) :
    slidingStep f ϕ m c = ϕ + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f ϕ m) c := rfl

/-- **Algorithm 2.1**: a sequence $\{\phi_k\}_{k \ge 0}$ is a *sliding sequence* for $(f, m)$ if
each $\phi_{k+1}$ is either $\phi_k$ (when $\phi_k$ is a root) or
$\phi_k + c_k y^{\tan\theta_{E_k}}$ for a nonzero root $c_k$ of $\mathcal{E}_{E_k}$. -/
def IsSlidingSequence (f : ℝ → ℝ → ℝ) (m : ℕ) (seq : ℕ → PuiseuxSeries) : Prop :=
  ∀ k : ℕ,
    (IsRootPuiseux f (seq k) ∧ seq (k + 1) = seq k) ∨
      (¬ IsRootPuiseux f (seq k) ∧
        ∃ c : ℂ, c ≠ 0 ∧ (newtonEdgePoly f (seq k) m).eval c = 0 ∧
          seq (k + 1) = slidingStep f (seq k) m c)

/-- When $f$ is mini-regular in $x$ of order $m \ge 1$, $(m, 0)$ is a Newton dot of
$f(X + \phi(Y), Y)$: `newtonDotCoeff f ϕ m 0 ≠ 0`. -/
theorem newtonDotCoeff_order_zero_ne_zero {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (ϕ : PuiseuxSeries) :
    newtonDotCoeff f ϕ m 0 ≠ 0 := by
  rw [newtonDotCoeff, puiseuxCoeff_shiftSeries, shiftCoeffAt]
  have hB : substTruncationBound ϕ 0 = 0 := by
    unfold substTruncationBound; simp
  rw [hB]
  have hIcc : Finset.Icc m (m + 0) = {m} := by simp
  have hrng : Finset.range (0 + 1) = {0} := by simp
  rw [hIcc, hrng, Finset.sum_singleton, Finset.sum_singleton, Nat.sub_self, pow_zero, pow_zero,
    mul_one, Nat.choose_self, Nat.cast_one, one_mul, one_eq_single_zero_one, puiseuxCoeff_single,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  intro h0
  exact hf.2.2 (Complex.ofReal_eq_zero.mp h0)

/-- If $f(0, 0) = 0$, then `substPuiseux f ϕ` has strictly positive order. -/
theorem zero_lt_puiseuxOrder_substPuiseux {f : ℝ → ℝ → ℝ} (hf0 : f 0 0 = 0) (ϕ : PuiseuxSeries) :
    (0 : WithTop ℚ) < puiseuxOrder (substPuiseux f ϕ) := by
  change ((0 : ℚ) : WithTop ℚ) < puiseuxOrder (substPuiseux f ϕ)
  rw [coe_lt_puiseuxOrder_iff]
  intro r hr
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact (coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f ϕ 0)) r hlt
  · rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt]
    have hB : substTruncationBound ϕ 0 = 0 := by unfold substTruncationBound; simp
    rw [hB]
    have hIcc : Finset.Icc 0 (0 + 0) = {0} := by simp
    have hrng : Finset.range (0 + 1) = {0} := by simp
    rw [hIcc, hrng, Finset.sum_singleton, Finset.sum_singleton]
    simp [hf0]

/-- Properties of `newtonEdgeSlope` when `IsMiniRegularInX f m` (`1 ≤ m`), `f 0 0 = 0`, and
`puiseuxOrder (substPuiseux f ϕ) = h₁`:
`h₁ / m ≤ newtonEdgeSlope f ϕ`, `0 < newtonEdgeSlope f ϕ`, for every `k ≥ 1` and `r : ℚ` with
`newtonDotCoeff f ϕ k r ≠ 0` we have `h₁ ≤ r + k * newtonEdgeSlope f ϕ` (with strict inequality
when `k > m`), and there exists `1 ≤ k₀ ≤ m` with `newtonDotCoeff f ϕ k₀ (h₁ - k₀ * s) ≠ 0`. -/
theorem newtonEdgeSlope_spec {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m)
    (hf0 : f 0 0 = 0) {ϕ : PuiseuxSeries} {h₁ : ℚ}
    (hh₁ : puiseuxOrder (substPuiseux f ϕ) = h₁) :
    h₁ / (m : ℚ) ≤ newtonEdgeSlope f ϕ m ∧
      0 < newtonEdgeSlope f ϕ m ∧
      (∀ (k : ℕ) (r : ℚ), 1 ≤ k → newtonDotCoeff f ϕ k r ≠ 0 →
        h₁ ≤ r + (k : ℚ) * newtonEdgeSlope f ϕ m) ∧
      (∀ (k : ℕ) (r : ℚ), m < k → newtonDotCoeff f ϕ k r ≠ 0 →
        h₁ < r + (k : ℚ) * newtonEdgeSlope f ϕ m) ∧
      ∃ k₀ ∈ Finset.Icc 1 m,
        newtonDotCoeff f ϕ k₀ (h₁ - (k₀ : ℚ) * newtonEdgeSlope f ϕ m) ≠ 0 := by
  have hm1 : 1 ≤ m := hf.one_le_order hf0
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm1
  have hh₁_pos : 0 < h₁ := WithTop.coe_lt_coe.mp (hh₁ ▸ zero_lt_puiseuxOrder_substPuiseux hf0 ϕ)
  set S := (Finset.Icc 1 m).biUnion fun k ↦
    ((supportLtFinset (shiftSeries f ϕ k) (h₁ + 1)).filter (fun r ↦ r ≤ h₁)).image
      fun r ↦ (h₁ - r) / (k : ℚ)
  have hm_mem : h₁ / (m : ℚ) ∈ S := by
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩,
      Finset.mem_image.mpr ⟨0, ?_, by ring⟩⟩
    rw [Finset.mem_filter, mem_supportLtFinset_iff]
    exact ⟨⟨newtonDotCoeff_order_zero_ne_zero hf ϕ, by linarith⟩, hh₁_pos.le⟩
  have hneS : S.Nonempty := ⟨_, hm_mem⟩
  have hs_eq : newtonEdgeSlope f ϕ m = S.max' hneS := by
    dsimp only [newtonEdgeSlope]
    rw [hh₁]
    change (if hS : S.Nonempty then S.max' hS else 0) = S.max' hneS
    split_ifs
    rfl
  rw [hs_eq]
  have hs_ge_hm : h₁ / (m : ℚ) ≤ S.max' hneS := Finset.le_max' S _ hm_mem
  have hs_pos : 0 < S.max' hneS := lt_of_lt_of_le (div_pos hh₁_pos hmpos) hs_ge_hm
  refine ⟨hs_ge_hm, hs_pos, ?_, ?_, ?_⟩
  · intro k r hk1 hdot
    have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hr_nn : 0 ≤ r := by
      by_contra hrneg
      push Not at hrneg
      exact hdot ((coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f ϕ k)) r hrneg)
    by_cases hkm : k ≤ m
    · by_cases hrh₁ : r ≤ h₁
      · have hmem : (h₁ - r) / (k : ℚ) ∈ S := by
          rw [Finset.mem_biUnion]
          refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩, Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
          rw [Finset.mem_filter, mem_supportLtFinset_iff]
          exact ⟨⟨hdot, by linarith⟩, hrh₁⟩
        have hle := Finset.le_max' S _ hmem
        rw [div_le_iff₀ hkpos] at hle
        linarith
      · push Not at hrh₁
        have : 0 < (k : ℚ) * S.max' hneS := mul_pos hkpos hs_pos
        linarith
    · push Not at hkm
      have hk_gt : (m : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hkm
      have hmul : h₁ < (k : ℚ) * (h₁ / (m : ℚ)) := by
        calc h₁ = (m : ℚ) * (h₁ / (m : ℚ)) := (mul_div_cancel₀ _ hmpos.ne').symm
          _ < (k : ℚ) * (h₁ / (m : ℚ)) :=
              mul_lt_mul_of_pos_right hk_gt (div_pos hh₁_pos hmpos)
      have hmul2 : (k : ℚ) * (h₁ / (m : ℚ)) ≤ (k : ℚ) * S.max' hneS :=
        mul_le_mul_of_nonneg_left hs_ge_hm hkpos.le
      linarith
  · intro k r hkm hdot
    have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hr_nn : 0 ≤ r := by
      by_contra hrneg
      push Not at hrneg
      exact hdot ((coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f ϕ k)) r hrneg)
    have hk_gt : (m : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hkm
    have hmul : h₁ < (k : ℚ) * (h₁ / (m : ℚ)) := by
      calc h₁ = (m : ℚ) * (h₁ / (m : ℚ)) := (mul_div_cancel₀ _ hmpos.ne').symm
        _ < (k : ℚ) * (h₁ / (m : ℚ)) :=
            mul_lt_mul_of_pos_right hk_gt (div_pos hh₁_pos hmpos)
    have hmul2 : (k : ℚ) * (h₁ / (m : ℚ)) ≤ (k : ℚ) * S.max' hneS :=
      mul_le_mul_of_nonneg_left hs_ge_hm hkpos.le
    linarith
  · have hmax_mem : S.max' hneS ∈ S := Finset.max'_mem S hneS
    rw [Finset.mem_biUnion] at hmax_mem
    obtain ⟨k₀, hk₀, hmax_mem'⟩ := hmax_mem
    rw [Finset.mem_image] at hmax_mem'
    obtain ⟨r₀, hr₀, heq⟩ := hmax_mem'
    rw [Finset.mem_filter, mem_supportLtFinset_iff] at hr₀
    have hk₀_pos : (0 : ℚ) < (k₀ : ℚ) :=
      Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk₀).1; omega)
    have hr₀_eq : r₀ = h₁ - (k₀ : ℚ) * S.max' hneS := by
      rw [← heq]; field_simp [hk₀_pos.ne']; ring
    exact ⟨k₀, hk₀, hr₀_eq ▸ hr₀.1.1⟩

/-- The edge polynomial $\mathcal{E}_{E_1}$ is nonconstant and has nonzero constant term
$\mathcal{E}_{E_1}(0) \ne 0$, so by `IsAlgClosed ℂ` it always has a nonzero complex root. -/
theorem exists_nonzero_root_newtonEdgePoly {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) {ϕ : PuiseuxSeries}
    (hϕ_not_root : substPuiseux f ϕ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (newtonEdgePoly f ϕ m).eval c = 0 := by
  obtain ⟨h₁, hh₁⟩ := exists_puiseuxOrder_eq_coe hϕ_not_root
  obtain ⟨_, _, _, _, k₀, hk₀, hdot_k₀⟩ := newtonEdgeSlope_spec hf hf0 hh₁
  have hk₀_mem : k₀ ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk₀).2)
  have hk₀_pos : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
  have hpoly_eq : newtonEdgePoly f ϕ m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.monomial k (newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m)) := by
    dsimp only [newtonEdgePoly]; rw [hh₁]
  have hcoeff_k₀ : (newtonEdgePoly f ϕ m).coeff k₀ ≠ 0 := by
    change (Polynomial.lcoeff ℂ k₀) (newtonEdgePoly f ϕ m) ≠ 0
    rw [hpoly_eq, map_sum, Finset.sum_eq_single k₀]
    · simp [hdot_k₀]
    · intro k _ hkne; simp [Polynomial.coeff_monomial, hkne]
    · intro hnot; exact absurd hk₀_mem hnot
  have hcoeff_0 : (newtonEdgePoly f ϕ m).coeff 0 ≠ 0 := by
    change (Polynomial.lcoeff ℂ 0) (newtonEdgePoly f ϕ m) ≠ 0
    rw [hpoly_eq, map_sum, Finset.sum_eq_single 0]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same, Nat.cast_zero,
        zero_mul, sub_zero, newtonDotCoeff]
      exact (puiseuxOrder_eq_coe_iff.mp hh₁).1
    · intro k _ hkne; simp [Polynomial.coeff_monomial, hkne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hnot
  have hdeg : 0 < (newtonEdgePoly f ϕ m).degree := by
    refine lt_of_lt_of_le ?_ (Polynomial.le_degree_of_ne_zero hcoeff_k₀)
    exact_mod_cast hk₀_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (newtonEdgePoly f ϕ m) hdeg.ne'
  rw [Polynomial.IsRoot.def] at hc
  refine ⟨c, ?_, hc⟩
  intro hc0; subst hc0
  rw [Polynomial.eval_eq_sum_range] at hc
  simp only [zero_pow_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
    Nat.zero_lt_succ, ↓reduceIte] at hc
  exact hcoeff_0 hc

end Papers.arxiv_2603_15532
