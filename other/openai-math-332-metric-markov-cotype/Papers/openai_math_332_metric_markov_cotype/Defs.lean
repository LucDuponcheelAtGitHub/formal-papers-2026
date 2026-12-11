module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul

/-!
# Definitions for Metric Markov Cotype Two of `ℓ₁`

Core definitions and elementary stochastic-matrix lemmas for the Lean 4 formalization of
OpenAI, *"Metric Markov Cotype Two of `ℓ₁`"* (October 5, 2026; Apache-2.0; commit `231fff3d8465`
at `https://github.com/openai/math`).

## Main definitions

- `ellOneReal`, `ellOneComplex`: the real and complex sequence spaces `ℓ₁(ℕ)` via Mathlib's `lp`.
- `IsProbVec`, `IsStochasticMatrix`, `IsStationary`, `IsReversible`: finite-state Markov chain
  matrix predicates (`main.tex:64-69`).
- `HasMetricMarkovCotypeTwo`, `metricMarkovCotypeTwoConst`: Mendel–Naor metric Markov cotype two
  and the optimal constant `N₂(X) ∈ [0, ∞]` (Definition 1.1, Eq. (1.1), `main.tex:71-83`).
- `HasMarkovTypeTwo`: Markov type two (Section 6, `main.tex:614-622`).
- `lipConst`: the least nonnegative Lipschitz constant `Lip(f)` (Section 1, `main.tex:127-129`).
- `weightedL1Norm`, `weightedInner`, `weightedHilbertSq`, `quarticPotential`: weighted cut-space
  functionals (Sections 2–3, `main.tex:206-211`, `292`).
- `cubicFlat`, `cubicFlatMap`: the cubic smoothing map `φ(r) = 3r² - 2r³` and its coordinatewise
  extension `Φ` (Section 3, `main.tex:282-285`).
-/

open scoped BigOperators ENNReal NNReal

namespace Papers.openai_math_332_metric_markov_cotype

public section

/-- The real Banach space `ℓ₁` of absolutely summable real sequences indexed by `ℕ`
(canonically isometrically isomorphic to `ℕ+`-indexed sequences in `main.tex:59-63`). -/
abbrev ellOneReal : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- The complex Banach space `ℓ₁(ℂ)` of absolutely summable complex sequences indexed by `ℕ`
(Corollary 6.1, `main.tex:596-599`). -/
abbrev ellOneComplex : Type := lp (fun _ : ℕ ↦ ℂ) 1

/-- A probability vector `π` on `Fin n` (zero coordinates are allowed; `main.tex:66-69`). -/
@[expose]
def IsProbVec {n : ℕ} (π : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1

/-- A row-stochastic `n × n` real matrix (`main.tex:64-66`). -/
@[expose]
def IsStochasticMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- Stationarity `π A = π` of a matrix `A` with respect to a vector `π` (`main.tex:68`). -/
@[expose]
def IsStationary {n : ℕ} (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, ∑ i, π i * A i j = π j

/-- Reversibility (detailed balance) `π_i A_{ij} = π_j A_{ji}` for all `i, j` (`main.tex:66-68`). -/
@[expose]
def IsReversible {n : ℕ} (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, π i * A i j = π j * A j i

/-- A pseudometric space `X` has *metric Markov cotype two* with constant `C > 0` if, for all
integers `n ≥ 1` and `t ≥ 1`, every probability vector `π` on `Fin n`, every `π`-reversible
stochastic matrix `A`, and all `x : Fin n → X`, there exists `y : Fin n → X` satisfying Eq. (1.1)
(Definition 1.1, `main.tex:71-81`). -/
@[expose]
def HasMetricMarkovCotypeTwo (X : Type*) [PseudoMetricSpace X] (C : ℝ) : Prop :=
  0 < C ∧
    ∀ (n t : ℕ), 1 ≤ n → 1 ≤ t →
      ∀ (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        IsProbVec π → IsStochasticMatrix A → IsReversible π A →
        ∀ x : Fin n → X, ∃ y : Fin n → X,
          ∑ i, π i * dist (x i) (y i) ^ 2 +
              (t : ℝ) * ∑ i, ∑ j, π i * A i j * dist (y i) (y j) ^ 2 ≤
            C ^ 2 * ∑ i, ∑ j,
              π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2

/-- The optimal metric Markov cotype two constant `N₂(X) ∈ [0, ∞]` (Definition 1.1,
`main.tex:82`), valued in `ℝ≥0∞` so spaces without finite metric Markov cotype two take value
`⊤`. -/
noncomputable def metricMarkovCotypeTwoConst (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (C : ℝ) (_ : HasMetricMarkovCotypeTwo X C), ENNReal.ofReal C

/-- A pseudometric space `Z` has *Markov type two* with constant `M > 0` if, for all integers
`n ≥ 1` and `t ≥ 1`, every probability vector `π` on `Fin n`, every `π`-reversible stochastic
matrix `A`, and all `u : Fin n → Z`, the `t`-step expected squared distance is bounded by
`M ^ 2 * t` times the one-step expected squared distance (Section 6, `main.tex:614-622`). -/
@[expose]
def HasMarkovTypeTwo (Z : Type*) [PseudoMetricSpace Z] (M : ℝ) : Prop :=
  0 < M ∧
    ∀ (n t : ℕ), 1 ≤ n → 1 ≤ t →
      ∀ (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        IsProbVec π → IsStochasticMatrix A → IsReversible π A →
        ∀ u : Fin n → Z,
          ∑ i, ∑ j, π i * (A ^ t) i j * dist (u i) (u j) ^ 2 ≤
            M ^ 2 * (t : ℝ) * ∑ i, ∑ j, π i * A i j * dist (u i) (u j) ^ 2

/-- The least nonnegative Lipschitz constant `Lip(f)` of a map `f` between pseudometric spaces
(Section 1, `main.tex:127-129`). -/
noncomputable def lipConst {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y}

/-- Weighted `ℓ₁` norm `‖u‖_{1,w} = ∑ b, w b * |u b|` on a finite index set `β`
(Lemma 2.1, `main.tex:208`). -/
@[expose]
def weightedL1Norm {β : Type*} [Fintype β] (w u : β → ℝ) : ℝ :=
  ∑ b, w b * |u b|

/-- Weighted Hilbert inner product `⟨u, v⟩_H = ∑ b, w b * u b * v b` on `β → ℝ`
(Section 3, `main.tex:280-281`). -/
@[expose]
def weightedInner {β : Type*} [Fintype β] (w u v : β → ℝ) : ℝ :=
  ∑ b, w b * u b * v b

/-- Squared weighted Hilbert norm `‖u‖_H^2 = ∑ b, w b * u b ^ 2` on `β → ℝ`
(Lemma 2.1, `main.tex:210`). -/
@[expose]
def weightedHilbertSq {β : Type*} [Fintype β] (w u : β → ℝ) : ℝ :=
  ∑ b, w b * u b ^ 2

/-- Quartic potential `F_e(u) = ‖u - e‖_H^4` centered at `e` (Lemma 3.1, `main.tex:292`). -/
@[expose]
def quarticPotential {β : Type*} [Fintype β] (w e u : β → ℝ) : ℝ :=
  weightedHilbertSq w (u - e) ^ 2

/-- The cubic cut-smoothing polynomial `φ(r) = 3r² - 2r³` (Section 3, `main.tex:283`). -/
@[expose]
def cubicFlat (r : ℝ) : ℝ :=
  3 * r ^ 2 - 2 * r ^ 3

/-- The coordinatewise cubic smoothing map `Φ(u)_b = φ(u_b)` (Section 3, `main.tex:284`). -/
@[expose]
def cubicFlatMap {β : Type*} (u : β → ℝ) (b : β) : ℝ :=
  cubicFlat (u b)

theorem weightedInner_eq {β : Type*} [Fintype β] (w u v : β → ℝ) :
    weightedInner w u v = ∑ b, w b * u b * v b := by rfl

theorem weightedHilbertSq_eq {β : Type*} [Fintype β] (w u : β → ℝ) :
    weightedHilbertSq w u = ∑ b, w b * u b ^ 2 := by rfl

theorem quarticPotential_eq {β : Type*} [Fintype β] (w e u : β → ℝ) :
    quarticPotential w e u = weightedHilbertSq w (u - e) ^ 2 := by rfl

theorem cubicFlat_eq (r : ℝ) : cubicFlat r = 3 * r ^ 2 - 2 * r ^ 3 := by rfl

/-! ### Stochastic-matrix API -/

theorem IsProbVec.nonneg {n : ℕ} {π : Fin n → ℝ} (hπ : IsProbVec π) (i : Fin n) :
    0 ≤ π i :=
  hπ.left i

theorem IsProbVec.sum_eq_one {n : ℕ} {π : Fin n → ℝ} (hπ : IsProbVec π) :
    ∑ i, π i = 1 :=
  hπ.right

theorem IsProbVec.le_one {n : ℕ} {π : Fin n → ℝ} (hπ : IsProbVec π) (i : Fin n) :
    π i ≤ 1 := by
  rw [← hπ.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hπ.nonneg j) (Finset.mem_univ i)

theorem IsStochasticMatrix.nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (i j : Fin n) : 0 ≤ A i j :=
  hA.left i j

theorem IsStochasticMatrix.row_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (i : Fin n) : ∑ j, A i j = 1 :=
  hA.right i

theorem IsStochasticMatrix.le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (i j : Fin n) : A i j ≤ 1 := by
  rw [← hA.row_sum i]
  exact Finset.single_le_sum (fun k _ ↦ hA.nonneg i k) (Finset.mem_univ j)

theorem IsReversible.isStationary {n : ℕ} {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (hrev : IsReversible π A) : IsStationary π A := by
  intro j
  calc ∑ i, π i * A i j
      = ∑ i, π j * A j i := Finset.sum_congr rfl fun i _ ↦ hrev i j
    _ = π j * ∑ i, A j i := (Finset.mul_sum _ _ _).symm
    _ = π j := by rw [hA.row_sum j, mul_one]

theorem IsStochasticMatrix.one (n : ℕ) : IsStochasticMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply]

theorem IsStochasticMatrix.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (hB : IsStochasticMatrix B) : IsStochasticMatrix (A * B) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.nonneg i k) (hB.nonneg k j)
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB.row_sum, mul_one, hA.row_sum]

theorem IsStochasticMatrix.pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) : ∀ s : ℕ, IsStochasticMatrix (A ^ s)
  | 0 => by simpa [pow_zero] using IsStochasticMatrix.one n
  | s + 1 => by simpa [pow_succ] using (hA.pow s).mul hA

theorem IsStationary.pow {n : ℕ} {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hstat : IsStationary π A) : ∀ s : ℕ, IsStationary π (A ^ s)
  | 0 => fun j ↦ by simp [Matrix.one_apply]
  | s + 1 => fun j ↦ by
      simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hre : ∀ k : Fin n, ∑ i : Fin n, π i * ((A ^ s) i k * A k j) = π k * A k j := by
        intro k
        simp_rw [← mul_assoc, ← Finset.sum_mul, hstat.pow s k]
      simp_rw [hre, hstat j]

theorem IsReversible.pow {n : ℕ} {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hrev : IsReversible π A) : ∀ s : ℕ, IsReversible π (A ^ s)
  | 0 => fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · simp only [pow_zero, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), mul_zero]
  | s + 1 => fun i j ↦ by
      calc π i * (A ^ (s + 1)) i j
          = ∑ k, π i * (A ^ s) i k * A k j := by
              simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        _ = ∑ k, π k * (A ^ s) k i * A k j :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hrev.pow s i k]
        _ = ∑ k, π j * A j k * (A ^ s) k i :=
              Finset.sum_congr rfl fun k _ ↦ by rw [mul_right_comm, hrev k j]
        _ = π j * (A ^ (s + 1)) j i := by
              simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem metricMarkovCotypeTwoConst_le {X : Type*} [PseudoMetricSpace X] {C : ℝ}
    (h : HasMetricMarkovCotypeTwo X C) :
    metricMarkovCotypeTwoConst X ≤ ENNReal.ofReal C :=
  iInf₂_le C h

theorem le_metricMarkovCotypeTwoConst {X : Type*} [PseudoMetricSpace X] {b : ℝ≥0∞}
    (hb : ∀ C : ℝ, HasMetricMarkovCotypeTwo X C → b ≤ ENNReal.ofReal C) :
    b ≤ metricMarkovCotypeTwoConst X :=
  le_iInf₂ hb

/-! ### Least Lipschitz constant API -/

theorem lipConst_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : 0 ≤ lipConst f :=
  Real.sInf_nonneg fun _ hL ↦ hL.left

theorem lipConst_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y) :
    lipConst f ≤ L :=
  csInf_le ⟨0, fun _ hM ↦ hM.left⟩ ⟨hL, hf⟩

theorem le_lipConst {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {b : ℝ} (hf : ∃ L : ℝ≥0, LipschitzWith L f)
    (hb : ∀ L : ℝ, 0 ≤ L → (∀ x y, dist (f x) (f y) ≤ L * dist x y) → b ≤ L) :
    b ≤ lipConst f := by
  obtain ⟨L, hL⟩ := hf
  exact le_csInf ⟨(L : ℝ), L.coe_nonneg, hL.dist_le_mul⟩ fun M hM ↦ hb M hM.left hM.right

theorem dist_le_lipConst_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : ∃ L : ℝ≥0, LipschitzWith L f) (x y : X) :
    dist (f x) (f y) ≤ lipConst f * dist x y := by
  obtain ⟨L₀, hL₀⟩ := hf
  by_cases hxy : dist x y = 0
  · have h0 : dist (f x) (f y) ≤ 0 := by simpa [hxy] using hL₀.dist_le_mul x y
    rw [hxy, mul_zero]
    exact h0
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    rw [← div_le_iff₀ hpos]
    exact le_lipConst ⟨L₀, hL₀⟩ fun L _ hL ↦ (div_le_iff₀ hpos).2 (hL x y)

theorem lipschitzWith_lipConst {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : ∃ L : ℝ≥0, LipschitzWith L f) :
    LipschitzWith ⟨lipConst f, lipConst_nonneg f⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ dist_le_lipConst_mul hf x y

/-! ### Cubic smoothing and weighted-norm basic lemmas -/

@[simp]
theorem cubicFlat_zero : cubicFlat 0 = 0 := by
  simp [cubicFlat]

@[simp]
theorem cubicFlat_one : cubicFlat 1 = 1 := by
  simp only [cubicFlat]
  norm_num

theorem cubicFlat_one_sub (r : ℝ) : cubicFlat (1 - r) = 1 - cubicFlat r := by
  simp only [cubicFlat]
  ring

theorem cubicFlat_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    cubicFlat r ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hr with ⟨hr0, hr1⟩
  simp only [cubicFlat, Set.mem_Icc]
  constructor
  · nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg (1 - r)]

theorem cubicFlat_eq_prob_two_of_three (r : ℝ) :
    3 * r ^ 2 * (1 - r) + r ^ 3 = cubicFlat r := by
  simp only [cubicFlat]
  ring

theorem cubicFlatMap_of_binary {β : Type*} {e : β → ℝ} (he : ∀ b, e b = 0 ∨ e b = 1) :
    cubicFlatMap e = e := by
  funext b
  rcases he b with h0 | h1
  · simp [cubicFlatMap, h0]
  · simp [cubicFlatMap, h1]

theorem weightedL1Norm_nonneg {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) (u : β → ℝ) : 0 ≤ weightedL1Norm w u :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw b) (abs_nonneg (u b))

theorem weightedL1Norm_comm {β : Type*} [Fintype β] (w u v : β → ℝ) :
    weightedL1Norm w (u - v) = weightedL1Norm w (v - u) :=
  Finset.sum_congr rfl fun b _ ↦ by simp [abs_sub_comm]

theorem weightedHilbertSq_nonneg {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) (u : β → ℝ) : 0 ≤ weightedHilbertSq w u :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw b) (sq_nonneg (u b))

end

end Papers.openai_math_332_metric_markov_cotype
