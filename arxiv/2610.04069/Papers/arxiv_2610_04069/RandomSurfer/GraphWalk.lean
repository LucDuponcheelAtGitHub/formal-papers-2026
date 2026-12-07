module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.StochasticOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2610_04069.KnownKernel.Basic

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Kernel.Reachability

/-!
# Random Surfer Model on Unweighted and Weighted Graphs

Formalizes the Markov chain models of Section 3 (`sec-application-random-surfer.tex`) in
`arXiv:2610.04069v1`:

* **Unweighted random surfer** (`randomSurferKernel`, `randomSurferPi`): uniform neighbor
  transition kernel `P(y | x) = 1 / deg(x)` for `{x, y} ∈ E` on a finite simple graph, stationary
  distribution `π(x) = deg(x) / (2 |E|)`, detailed balance (`IsReversible`) and stationarity
  (`Invariant`), irreducibility and unique invariant probability distribution on nontrivial
  connected graphs, equivalence of kernel aperiodicity and non-bipartiteness
  (`isAperiodic_randomSurferKernel_iff_not_isBipartite`), uniform ergodicity
  (`isUniformlyErgodic_randomSurferKernel`), `L²(π)` self-adjointness, real spectrum, and positive
  spectral-gap contraction (`l2Inner_pow_mulVec_le_randomSurfer`).
* **Non-doubly-stochastic witness** (`pawGraph`): explicit 4-vertex connected non-bipartite graph
  with non-constant degrees whose random surfer kernel is not doubly stochastic.
* **Weighted random surfer** (`weightedSurferKernel`, `weightedSurferPi`): transition kernel
  `P(y | x) = w(x, y) / ∑_z w(x, z)` for symmetric nonnegative edge weights `w`, stationary law
  `π(x) = (∑_y w(x, y)) / ∑_{a, b} w(a, b)`, reversibility, irreducibility on connected positive
  support graphs (`supportGraph`), aperiodicity when a self-loop `w(x, x) > 0` exists or the support
  graph is non-bipartite, and uniform ergodicity (`isUniformlyErgodic_weightedSurferKernel`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Graph Bipartiteness, Ergodicity, and Spectral Helpers -/

section Helpers

private lemma exists_isDoeblinMinorized_of_isIrreducible_of_isAperiodic
    {V : Type*} [MeasurableSpace V] [Finite V] [Nonempty V]
    {κ : Kernel V V} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count] (hAp : κ.IsAperiodic) :
    ∃ (n₀ : ℕ) (ε : ℝ) (ν : Measure V),
      0 < n₀ ∧ 0 < ε ∧ IsProbabilityMeasure ν ∧ IsDoeblinMinorized (κ ^ n₀) ε ν := by
  cases nonempty_fintype V
  obtain ⟨y₀⟩ := ‹Nonempty V›
  choose N hN using fun x ↦ eventually_atTop.mp (hAp.eventually_pos_pow_apply_singleton x y₀)
  set n₀ : ℕ := max (Finset.univ.sup N) 1
  have hn₀ : 0 < n₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)
  have hpos_all : ∀ x : V, 0 < ((κ ^ n₀) x).real {y₀} := fun x ↦ ENNReal.toReal_pos
    (hN x n₀ ((Finset.le_sup (Finset.mem_univ x)).trans (le_max_left _ 1))).ne'
    (measure_ne_top _ _)
  set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : V ↦ ((κ ^ n₀) x).real {y₀})
  have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hpos_all x
  refine ⟨n₀, ε, Measure.dirac y₀, hn₀, hε, inferInstance,
    isDoeblinMinorized_iff.mpr ⟨hε.le, inferInstance, fun x B hB ↦ ?_⟩⟩
  by_cases hy₀B : y₀ ∈ B
  · have hsing : ENNReal.ofReal ε ≤ (κ ^ n₀) x {y₀} :=
      (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ x))).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _))
    rw [Measure.dirac_apply' _ hB, Set.indicator_of_mem hy₀B, Pi.one_apply, mul_one]
    exact hsing.trans (measure_mono (Set.singleton_subset_iff.mpr hy₀B))
  · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem hy₀B, mul_zero]; exact bot_le

private lemma walk_even_length_iff_coloring_eq {V : Type*} {G : SimpleGraph V}
    (C : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) : Even p.length ↔ C u = C v := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hab : C a ≠ C b := C.valid hadj
    have hstep : C b = C c ↔ C a ≠ C c := by
      revert hab; generalize C a = x; generalize C b = y; generalize C c = z; decide +revert
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih, hstep, not_ne_iff]

private lemma isBipartite_of_forall_closed_walk_even {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ : V) (heven : ∀ p : G.Walk v₀ v₀, Even p.length) :
    G.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ ⟨(hconn v₀ x).some.length % 2, Nat.mod_lt _ two_pos⟩) fun {x y} hxy hEq ↦ ?_⟩
  have hclosed := heven ((hconn v₀ x).some.append (.cons hxy (hconn v₀ y).some.reverse))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_reverse, Nat.even_iff] at hclosed
  have hmod : (hconn v₀ x).some.length % 2 = (hconn v₀ y).some.length % 2 := congrArg Fin.val hEq
  omega

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    [Nontrivial V] (hconn : G.Connected) (v : V) : ∃ w : V, G.Adj v w := by
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl huv.symm
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

private lemma isBipartite_of_not_isAperiodic {V : Type*} [MeasurableSpace V]
    [Nontrivial V] (G : SimpleGraph V)
    (hconn : G.Connected) {κ : Kernel V V} [κ.IsIrreducible Measure.count]
    (hwalk : ∀ (v : V) (p : G.Walk v v), 0 < p.length → 0 < (κ ^ p.length) v {v})
    (hnAp : ¬ κ.IsAperiodic) : G.IsBipartite := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := exists_adj_of_connected_nontrivial hconn v₀
  have hdvd2 : κ.period v₀ ∣ 2 := Kernel.period_dvd_of_mem_returnLengths
    (Kernel.mem_returnLengths.mpr ⟨by norm_num, hwalk v₀ (.cons hw₀ (.cons hw₀.symm .nil))
      (by simp)⟩)
  have hne1 : κ.period v₀ ≠ 1 := by rwa [Kernel.isAperiodic_iff_period_eq_one v₀] at hnAp
  have hper2 : κ.period v₀ = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hne1
  refine isBipartite_of_forall_closed_walk_even hconn v₀ fun p ↦ ?_
  rcases Nat.eq_zero_or_pos p.length with h0 | hpos
  · exact h0 ▸ ⟨0, rfl⟩
  · exact even_iff_two_dvd.mpr (hper2 ▸ Kernel.period_dvd_of_mem_returnLengths
      (Kernel.mem_returnLengths.mpr ⟨hpos, hwalk v₀ p hpos⟩))

/-- Real transition matrix `P x y = (κ x).real {y}` associated with a kernel `κ`. -/
def kernelMatrix {V : Type*} [MeasurableSpace V] (κ : Kernel V V) : Matrix V V ℝ :=
  fun x y ↦ (κ x).real {y}

/-- Probability mass vector `πVec x = π.real {x}` associated with a measure `π`. -/
def measureVec {V : Type*} [MeasurableSpace V] (π : Measure V) : V → ℝ := fun x ↦ π.real {x}

/-- Weighted inner product `∑ x, π x * (f x * g x)` in `L²(π)`. -/
def surferL2Inner {V : Type*} [Fintype V] (π f g : V → ℝ) : ℝ := ∑ x : V, π x * (f x * g x)

/-- Second-largest eigenvalue modulus `max_{μ ≠ 1} ‖μ‖` in `spectrum ℂ (P.map Complex.ofReal)`. -/
def surferSecondEigenvalueAbs {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, μ ∈ spectrum ℂ (P.map Complex.ofReal) ∧ μ ≠ 1 ∧ r = ‖μ‖}

/-- Spectral gap `γ = 1 - max_{μ ≠ 1} ‖μ‖` of a real transition matrix `P`. -/
def surferSpectralGap {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) : ℝ :=
  1 - surferSecondEigenvalueAbs P

private lemma kernelMatrix_row_sum {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ] (x : V) :
    ∑ y : V, kernelMatrix κ x y = 1 := by
  have hsum : ∑ y : V, (κ x) {y} = 1 := by simp
  have hreal := ENNReal.toReal_sum (s := Finset.univ) (fun y _ ↦ measure_ne_top (κ x) {y})
  rw [hsum, ENNReal.toReal_one] at hreal
  simpa only [kernelMatrix, Measure.real] using hreal.symm

private lemma kernelMatrix_mulVec_one {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ] :
    kernelMatrix κ *ᵥ (fun _ : V ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
  ext x; simp [Matrix.mulVec, dotProduct, kernelMatrix_row_sum]

private lemma kernelMatrix_reversible_eq {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] {κ : Kernel V V} {π : Measure V}
    (hrev : κ.IsReversible π) (x y : V) :
    measureVec π x * kernelMatrix κ x y = measureVec π y * kernelMatrix κ y x := by
  have hmul := congrArg ENNReal.toReal ((Kernel.isReversible_iff_singleton.mp hrev) x y)
  simpa only [kernelMatrix, measureVec, Measure.real, ENNReal.toReal_mul] using hmul

private lemma kernelMatrix_pow_entry {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V] [DecidableEq V]
    (κ : Kernel V V) [IsFiniteKernel κ] (t : ℕ) (x y : V) :
    (kernelMatrix κ ^ t) x y = ((κ ^ t) x).real {y} := by
  have heq : kernelMatrix κ = κ.toMatrix.map NNReal.toRealHom := by
    ext a b
    have hc := congrArg ENNReal.toReal (Kernel.coe_toMatrix_apply κ a b)
    rw [ENNReal.coe_toReal] at hc
    rw [kernelMatrix, Matrix.map_apply, NNReal.coe_toRealHom, Measure.real]; exact hc.symm
  rw [heq, ← RingHom.mapMatrix_apply, ← map_pow, ← Kernel.toMatrix_pow,
    RingHom.mapMatrix_apply, Matrix.map_apply, NNReal.coe_toRealHom]
  have hc := congrArg ENNReal.toReal (Kernel.coe_toMatrix_apply (κ ^ t) x y)
  rw [ENNReal.coe_toReal] at hc; exact hc

private lemma isPrimitive_kernelMatrix_of_isIrreducible_of_isAperiodic {V : Type*}
    [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V] [DecidableEq V]
    (κ : Kernel V V) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count] (hAp : κ.IsAperiodic) :
    (kernelMatrix κ).IsPrimitive := by
  choose N hN using fun p : V × V ↦
    eventually_atTop.mp (hAp.eventually_pos_pow_apply_singleton p.1 p.2)
  set K : ℕ := Finset.univ.sup N + 1
  refine ⟨fun _ _ ↦ measureReal_nonneg, K, Nat.succ_pos _, fun x y ↦ ?_⟩
  rw [kernelMatrix_pow_entry]
  exact ENNReal.toReal_pos
    (hN (x, y) K ((Finset.le_sup (Finset.mem_univ (x, y))).trans (Nat.le_succ _))).ne'
    (measure_ne_top _ _)

private lemma symmKernelMatrix_isSymm {V : Type*} {P : Matrix V V ℝ} {π : V → ℝ}
    (hrev : ∀ x y, π x * P x y = π y * P y x) (hπ : ∀ x, 0 < π x) :
    Matrix.IsSymm (fun x y ↦ √(π x) * P x y / √(π y)) := by
  ext x y; change √(π y) * P y x / √(π x) = √(π x) * P x y / √(π y)
  rw [div_eq_div_iff (Real.sqrt_pos.mpr (hπ x)).ne' (Real.sqrt_pos.mpr (hπ y)).ne']
  calc √(π y) * P y x * √(π y) = (√(π y) * √(π y)) * P y x := by ring
    _ = π y * P y x := by rw [Real.mul_self_sqrt (hπ y).le]
    _ = π x * P x y := (hrev x y).symm
    _ = (√(π x) * √(π x)) * P x y := by rw [Real.mul_self_sqrt (hπ x).le]
    _ = √(π x) * P x y * √(π x) := by ring

private lemma symmKernelMatrix_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) {π : V → ℝ} (hπ : ∀ x, 0 < π x) :
    Matrix.charpoly (fun x y ↦ √(π x) * P x y / √(π y)) = P.charpoly := by
  have heq : (fun x y ↦ √(π x) * P x y / √(π y) : Matrix V V ℝ) =
      Matrix.diagonal (fun x ↦ √(π x)) * P * Matrix.diagonal (fun x ↦ (√(π x))⁻¹) := by
    ext x y; simp [Matrix.mul_apply, Matrix.diagonal_apply, div_eq_mul_inv]
  have hinv : Matrix.diagonal (fun x ↦ (√(π x))⁻¹) * Matrix.diagonal (fun x ↦ √(π x)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun x ↦ (√(π x))⁻¹ * √(π x)) = fun _ ↦ 1 from
        funext fun x ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ x)).ne', Matrix.diagonal_one]
  rw [heq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

private lemma l2Inner_pow_mulVec_le_of_reversible_primitive {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} {π : V → ℝ}
    (hP1 : P *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)))
    (hrev : ∀ x y, π x * P x y = π y * P y x) (hπ : ∀ x, 0 < π x) (hPrim : P.IsPrimitive)
    (t : ℕ) {f : V → ℝ} (hf : surferL2Inner π f (fun _ ↦ 1) = 0) :
    surferL2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) ≤
      (1 - surferSpectralGap P) ^ (2 * t) * surferL2Inner π f f := by
  set S : Matrix V V ℝ := fun x y ↦ √(π x) * P x y / √(π y)
  have hS_herm : S.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (symmKernelMatrix_isSymm hrev hπ)
  let b := hS_herm.eigenvectorBasis; let eig := hS_herm.eigenvalues
  have heig_mem : ∀ i : V, (eig i : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) := fun i ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, show P.map Complex.ofReal =
      P.map Complex.ofRealHom from rfl, Matrix.charpoly_map, ← symmKernelMatrix_charpoly_eq P hπ]
    have hroot : S.charpoly.IsRoot (eig i) := by
      rw [Polynomial.IsRoot, hS_herm.charpoly_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eig])
    simpa [Complex.ofRealHom_eq_coe] using hroot.map Complex.ofRealHom
  have heig_bound : ∀ i : V, eig i ≠ 1 → |eig i| ≤ surferSecondEigenvalueAbs P := by
    intro i hne
    have hfin : {r : ℝ | ∃ μ : ℂ, μ ∈ spectrum ℂ (P.map Complex.ofReal) ∧ μ ≠ 1 ∧ r = ‖μ‖}.Finite :=
      ((P.map Complex.ofReal).finite_spectrum.image norm).subset fun _ ⟨μ, hμ, _, hr⟩ ↦
        ⟨μ, hμ, hr.symm⟩
    exact le_csSup hfin.bddAbove ⟨(eig i : ℂ), heig_mem i, by exact_mod_cast hne,
      by simp [Complex.norm_real, Real.norm_eq_abs]⟩
  have hD_pow : Matrix.diagonal (fun x ↦ √(π x)) * P ^ t =
      S ^ t * Matrix.diagonal (fun x ↦ √(π x)) := by
    have h1 : Matrix.diagonal (fun x ↦ √(π x)) * P = S * Matrix.diagonal (fun x ↦ √(π x)) := by
      ext x y; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hπ y)).ne').symm
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← pow_succ']
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun x ↦ √(π x))
  let v₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun x ↦ √(π x) * f x)
  have huv : ⟪u, v₀⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← hf, surferL2Inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (√(π x) * f x) * star (√(π x)) = π x * (f x * 1)
    rw [star_trivial, mul_one, mul_right_comm, Real.mul_self_sqrt (hπ x).le]
  have hS_pow_v₀ : (S ^ t).toEuclideanLin v₀ =
      WithLp.toLp 2 (fun x ↦ √(π x) * (P ^ t *ᵥ f) x) := by
    ext x
    have hrow := congrFun (congrArg (fun M : Matrix V V ℝ ↦ M *ᵥ f) hD_pow) x
    have hv : Matrix.diagonal (fun y ↦ √(π y)) *ᵥ f = fun y ↦ √(π y) * f y := by
      ext y; simp [Matrix.mulVec_diagonal]
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hv] at hrow; exact hrow.symm
  have hL2_eq (g : V → ℝ) : surferL2Inner π g g =
      ‖(WithLp.toLp 2 (fun x ↦ √(π x) * g x) : EuclideanSpace ℝ V)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      surferL2Inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change π x * (g x * g x) = (√(π x) * g x) * star (√(π x) * g x)
    rw [star_trivial, mul_mul_mul_comm, Real.mul_self_sqrt (hπ x).le]
  have hinner_pow (i : V) (k : ℕ) : ⟪b i, (S ^ k).toEuclideanLin v₀⟫ = eig i ^ k * ⟪b i, v₀⟫ := by
    induction k with
    | zero => simp [Matrix.toLpLin_one]
    | succ k ih =>
      have hsymm : S.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_herm
      have hbeig : S.toEuclideanLin (b i) = eig i • b i := by
        ext x; simpa [Matrix.toLpLin_apply] using congrFun (hS_herm.mulVec_eigenvectorBasis i) x
      have hstep : (S ^ (k + 1)).toEuclideanLin v₀ = S.toEuclideanLin ((S ^ k).toEuclideanLin v₀) :=
        by ext x; simp only [Matrix.toLpLin_apply, pow_succ', Matrix.mulVec_mulVec]
      rw [hstep, ← hsymm (b i), hbeig, inner_smul_left, conj_trivial, ih]; ring
  have hvanish_one : ∀ i : V, eig i = 1 → ⟪b i, v₀⟫ = 0 := by
    intro i hi1; let w : V → ℝ := fun x ↦ b i x / √(π x)
    have hPw : P *ᵥ w = (1 : ℝ) • w := by
      ext x; have hbeig := congrFun (hS_herm.mulVec_eigenvectorBasis i) x
      change (S *ᵥ ⇑(b i)) x = (eig i • ⇑(b i)) x at hbeig
      rw [hi1, one_smul] at hbeig; simp only [Matrix.mulVec, dotProduct, S] at hbeig ⊢
      have hsum : ∑ y : V, (√(π x) * P x y / √(π y)) * b i y = √(π x) * ∑ y : V, P x y * w y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [w]; field_simp [(Real.sqrt_pos.mpr (hπ y)).ne']
      rw [hsum] at hbeig; simp only [Pi.smul_apply, smul_eq_mul, one_mul, w]
      exact (eq_div_iff (Real.sqrt_pos.mpr (hπ x)).ne').mpr (by rw [mul_comm]; exact hbeig)
    obtain ⟨c, hc⟩ := hPrim.isIrreducible.exists_eq_smul_of_mulVec_eq_smul
      (fun _ ↦ zero_lt_one) hP1 hPw
    have hbi_eq : b i = c • u := by
      ext x; have hcx := congrFun hc x
      simp only [w, Pi.smul_apply, smul_eq_mul, mul_one] at hcx
      change (b i) x = c * √(π x); rw [← hcx, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne']
    rw [hbi_eq, inner_smul_left, conj_trivial, huv, mul_zero]
  have hnorm_sq : ‖(S ^ t).toEuclideanLin v₀‖ ^ 2 ≤
      surferSecondEigenvalueAbs P ^ (2 * t) * ‖v₀‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right ((S ^ t).toEuclideanLin v₀), ← b.sum_sq_norm_inner_right v₀,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hinner_pow i t, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, abs_pow, ← pow_mul,
      mul_comm t 2]
    by_cases hi1 : eig i = 1
    · simp [hvanish_one i hi1]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (heig_bound i hi1) (2 * t)) (sq_nonneg _)
  rw [hL2_eq (P ^ t *ᵥ f), hL2_eq f, ← hS_pow_v₀]
  simpa only [surferSpectralGap, sub_sub_cancel] using hnorm_sq

end Helpers

/-! ### 2. Unweighted Random Surfer Model -/

section UnweightedSurfer

/-- Positive degree sum from nonemptiness and positive vertex degrees. -/
lemma sum_degrees_pos_of_forall_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : 0 < Fintype.card V ∧ ∀ x : V, 0 < G.degree x) :
    0 < ∑ x : V, G.degree x := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hE.1
  exact lt_of_lt_of_le (hE.2 x₀)
    (Finset.single_le_sum (f := fun x ↦ G.degree x) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ x₀))

section UnweightedPi

variable {V : Type*} [MeasurableSpace V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (hsum : 0 < ∑ x : V, G.degree x)

/-- Stationary degree distribution `π(x) = deg(x) / ∑_z deg(z)` of the unweighted random
surfer on `G`. -/
def randomSurferPi : Measure V :=
  (PMF.ofFintype
    (fun x : V ↦ ENNReal.ofReal ((G.degree x : ℝ) / (∑ z : V, (G.degree z : ℝ))))
    (by
      have hpos : (0 : ℝ) < ∑ z : V, (G.degree z : ℝ) := by exact_mod_cast hsum
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
        div_nonneg (Nat.cast_nonneg _) hpos.le), ← Finset.sum_div,
        div_self hpos.ne', ENNReal.ofReal_one])).toMeasure

instance isProbabilityMeasure_randomSurferPi :
    IsProbabilityMeasure (randomSurferPi G hsum) := by unfold randomSurferPi; infer_instance

variable [MeasurableSingletonClass V]

@[simp]
theorem randomSurferPi_apply_singleton (x : V) :
    randomSurferPi G hsum {x} =
      ENNReal.ofReal ((G.degree x : ℝ) / (∑ z : V, (G.degree z : ℝ))) := by
  rw [randomSurferPi, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.ofFintype_apply]

theorem randomSurferPi_real_apply_singleton (x : V) :
    (randomSurferPi G hsum).real {x} = (G.degree x : ℝ) / (∑ z : V, (G.degree z : ℝ)) := by
  rw [Measure.real, randomSurferPi_apply_singleton,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (by positivity))]

theorem randomSurferPi_apply_singleton_eq_div_twice_edges (x : V) :
    randomSurferPi G hsum {x} =
      ENNReal.ofReal ((G.degree x : ℝ) / (2 * (G.edgeFinset.card : ℝ))) := by
  rw [randomSurferPi_apply_singleton,
    show (∑ z : V, (G.degree z : ℝ)) = 2 * G.edgeFinset.card by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges]

theorem randomSurferPi_real_apply_singleton_eq_div_twice_edges (x : V) :
    (randomSurferPi G hsum).real {x} = (G.degree x : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [randomSurferPi_real_apply_singleton,
    show (∑ z : V, (G.degree z : ℝ)) = 2 * G.edgeFinset.card by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges]

end UnweightedPi

section UnweightedKernel

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ x : V, 0 < G.degree x)

/-- The unweighted random surfer transition kernel on a finite simple graph `G` with positive
vertex degrees: from `x`, transitions uniformly to a neighbor `y` with probability `1 / deg(x)`. -/
def randomSurferKernel : Kernel V V :=
  Kernel.ofPMF fun x ↦ PMF.ofFinset
    (fun y ↦ if G.Adj x y then ENNReal.ofReal ((G.degree x : ℝ)⁻¹) else 0) (G.neighborFinset x)
    (by
      have hpos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr (hdeg x)
      calc ∑ y ∈ G.neighborFinset x,
            (if G.Adj x y then ENNReal.ofReal ((G.degree x : ℝ)⁻¹) else 0)
          = ∑ _y ∈ G.neighborFinset x, ENNReal.ofReal ((G.degree x : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun y hy ↦ ite_eq_left ((G.mem_neighborFinset x y).mp hy)
        _ = ENNReal.ofReal ((G.degree x : ℝ) * (G.degree x : ℝ)⁻¹) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = 1 := by rw [mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one])
    (fun y hy ↦ ite_eq_right fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj))

instance isMarkovKernel_randomSurferKernel :
    IsMarkovKernel (randomSurferKernel G hdeg) := by unfold randomSurferKernel; infer_instance

@[simp]
theorem randomSurferKernel_apply_singleton (x y : V) :
    randomSurferKernel G hdeg x {y} =
      if G.Adj x y then ENNReal.ofReal ((G.degree x : ℝ)⁻¹) else 0 := by
  rw [randomSurferKernel, Kernel.ofPMF_apply_singleton, PMF.ofFinset_apply]

theorem randomSurferKernel_apply_singleton_of_adj {x y : V} (hxy : G.Adj x y) :
    randomSurferKernel G hdeg x {y} = ENNReal.ofReal ((G.degree x : ℝ)⁻¹) := by simp [hxy]

theorem randomSurferKernel_apply_singleton_of_not_adj {x y : V} (hxy : ¬ G.Adj x y) :
    randomSurferKernel G hdeg x {y} = 0 := by simp [hxy]

theorem randomSurferKernel_real_apply_singleton (x y : V) :
    (randomSurferKernel G hdeg x).real {y} = if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 := by
  rw [Measure.real, randomSurferKernel_apply_singleton]
  by_cases hxy : G.Adj x y
  · simp [hxy, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]
  · simp [hxy]

theorem randomSurferKernel_apply_eq_sum_dirac (x : V) :
    randomSurferKernel G hdeg x =
      ∑ y ∈ G.neighborFinset x, ENNReal.ofReal ((G.degree x : ℝ)⁻¹) • Measure.dirac y := by
  refine Measure.ext_iff_singleton.mpr fun z ↦ ?_
  rw [randomSurferKernel_apply_singleton, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton z)]
  by_cases hxz : G.Adj x z
  · rw [ite_eq_left hxz, Finset.sum_eq_single z]
    · simp
    · intro y _ hyz; simp [hyz]
    · intro hnot; exact absurd ((G.mem_neighborFinset x z).mpr hxz) hnot
  · rw [ite_eq_right hxz, Finset.sum_eq_zero]; intro y hy
    have hyz : y ≠ z := fun heq ↦ hxz (heq ▸ (G.mem_neighborFinset x y).mp hy); simp [hyz]

/-- Detailed balance for the unweighted random surfer kernel with respect to `randomSurferPi`. -/
theorem isReversible_randomSurferKernel (hsum : 0 < ∑ x : V, G.degree x) :
    (randomSurferKernel G hdeg).IsReversible (randomSurferPi G hsum) := by
  rw [Kernel.isReversible_iff_singleton]; intro x y
  have hS : (0 : ℝ) < ∑ z : V, (G.degree z : ℝ) := by exact_mod_cast hsum
  by_cases hxy : G.Adj x y
  · have hdx : (G.degree x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg x)).ne'
    have hdy : (G.degree y : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg y)).ne'
    rw [randomSurferPi_apply_singleton, randomSurferPi_apply_singleton,
      randomSurferKernel_apply_singleton_of_adj G hdeg hxy,
      randomSurferKernel_apply_singleton_of_adj G hdeg hxy.symm,
      ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hS.le),
      ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hS.le)]
    congr 1; field_simp [hdx, hdy]
  · simp [randomSurferKernel_apply_singleton_of_not_adj G hdeg hxy,
      randomSurferKernel_apply_singleton_of_not_adj G hdeg (fun h ↦ hxy h.symm)]

/-- Stationarity of `randomSurferPi` under `randomSurferKernel`. -/
theorem invariant_randomSurferKernel (hsum : 0 < ∑ x : V, G.degree x) :
    (randomSurferKernel G hdeg).Invariant (randomSurferPi G hsum) :=
  (isReversible_randomSurferKernel G hdeg hsum).invariant

/-- Exact correspondence between positive `n`-step transition probabilities of `randomSurferKernel`
and graph walks of length `n`. -/
theorem pow_randomSurferKernel_apply_singleton_pos_iff (n : ℕ) (x y : V) :
    0 < ((randomSurferKernel G hdeg) ^ n) x {y} ↔ ∃ p : G.Walk x y, p.length = n := by
  induction n generalizing x with
  | zero =>
    rw [show ((randomSurferKernel G hdeg) ^ 0 : Kernel V V) = Kernel.id from rfl, Kernel.id_apply]
    refine ⟨fun hpos ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have hxy : x = y := by
        by_contra hne
        simp [Measure.dirac_apply' _ (measurableSet_singleton y),
          Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne)] at hpos
      subst hxy; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · obtain rfl : x = y := SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hp)
      simp
  | succ n ih =>
    conv_lhs =>
      rw [show n + 1 = 1 + n by omega,
        Kernel.pow_add_apply_singleton (randomSurferKernel G hdeg) 1 n x y, pow_one, tsum_fintype]
    constructor
    · intro hpos
      obtain ⟨z, hmul⟩ : ∃ z : V,
          0 < randomSurferKernel G hdeg x {z} * ((randomSurferKernel G hdeg) ^ n) z {y} := by
        by_contra! hall
        have h0 : ∑ z : V, randomSurferKernel G hdeg x {z} *
            ((randomSurferKernel G hdeg) ^ n) z {y} = 0 :=
          Finset.sum_eq_zero fun z _ ↦ nonpos_iff_eq_zero.mp (hall z)
        exact absurd (h0 ▸ hpos) (lt_irrefl 0)
      have hstep : 0 < randomSurferKernel G hdeg x {z} :=
        pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hmul
      have htail : 0 < ((randomSurferKernel G hdeg) ^ n) z {y} :=
        pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hmul
      have hadj : G.Adj x z := by by_contra hnad; simp [hnad] at hstep
      obtain ⟨q, hq⟩ := (ih z).mp htail
      exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
    · rintro ⟨p, hp⟩; cases p with
      | nil => simp at hp
      | @cons _ z _ hadj q =>
        have hq : q.length = n := by rw [SimpleGraph.Walk.length_cons] at hp; omega
        have hstep : 0 < randomSurferKernel G hdeg x {z} := by
          rw [randomSurferKernel_apply_singleton_of_adj G hdeg hadj, ENNReal.ofReal_pos, inv_pos]
          exact Nat.cast_pos.mpr (hdeg x)
        exact lt_of_lt_of_le (ENNReal.mul_pos hstep.ne' ((ih z).mpr ⟨q, hq⟩).ne')
          (Finset.single_le_sum (f := fun b : V ↦ randomSurferKernel G hdeg x {b} *
            ((randomSurferKernel G hdeg) ^ n) b {y}) (fun _ _ ↦ bot_le) (Finset.mem_univ z))

/-- Irreducibility of `randomSurferKernel` on a preconnected finite graph with positive degrees. -/
theorem randomSurferKernel_isIrreducible_of_preconnected (hconn : G.Preconnected) :
    (randomSurferKernel G hdeg).IsIrreducible Measure.count := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ ?_
  obtain ⟨p⟩ := hconn x y
  exact (Kernel.reaches_def x y).mpr
    ⟨p.length, (pow_randomSurferKernel_apply_singleton_pos_iff G hdeg p.length x y).mpr ⟨p, rfl⟩⟩

/-- Every state is positive recurrent on a connected finite graph with positive degrees. -/
theorem isPositiveRecurrent_randomSurferKernel (hconn : G.Connected) (x : V) :
    (randomSurferKernel G hdeg).IsPositiveRecurrent x := by
  have := randomSurferKernel_isIrreducible_of_preconnected G hdeg hconn.preconnected
  exact (randomSurferKernel G hdeg).isPositiveRecurrent_of_finite x

/-- On a connected finite graph with positive degrees, `randomSurferPi` is the unique stationary
probability measure of `randomSurferKernel`. -/
theorem eq_randomSurferPi_of_invariant (hconn : G.Connected)
    (hsum : 0 < ∑ x : V, G.degree x) {μ : Measure V} [IsProbabilityMeasure μ]
    (hμ : (randomSurferKernel G hdeg).Invariant μ) : μ = randomSurferPi G hsum := by
  have := randomSurferKernel_isIrreducible_of_preconnected G hdeg hconn.preconnected
  exact hμ.eq_of_isProbabilityMeasure (invariant_randomSurferKernel G hdeg hsum)

/-- Unique stationary probability measure characterization for the unweighted random surfer. -/
theorem existsUnique_invariant_randomSurferKernel (hconn : G.Connected)
    (hsum : 0 < ∑ x : V, G.degree x) :
    ∃! π : Measure V, IsProbabilityMeasure π ∧ (randomSurferKernel G hdeg).Invariant π :=
  ⟨randomSurferPi G hsum, ⟨inferInstance, invariant_randomSurferKernel G hdeg hsum⟩,
    fun _ ⟨_, hinv⟩ ↦ eq_randomSurferPi_of_invariant G hdeg hconn hsum hinv⟩

/-- A connected unweighted random surfer kernel on a nontrivial finite graph is aperiodic if and
only if the underlying graph is not bipartite (`sec-application-random-surfer.tex` L15). -/
theorem isAperiodic_randomSurferKernel_iff_not_isBipartite [Nontrivial V] (hconn : G.Connected) :
    (randomSurferKernel G hdeg).IsAperiodic ↔ ¬ G.IsBipartite := by
  set P : Kernel V V := randomSurferKernel G hdeg
  have := randomSurferKernel_isIrreducible_of_preconnected G hdeg hconn.preconnected
  obtain ⟨v₀⟩ := hconn.nonempty; constructor
  · rintro hAp ⟨C⟩
    have heven : ∀ n ∈ P.returnLengths v₀, 2 ∣ n := fun n hn ↦ by
      rw [Kernel.mem_returnLengths] at hn
      obtain ⟨p, rfl⟩ := (pow_randomSurferKernel_apply_singleton_pos_iff G hdeg n v₀ v₀).mp hn.2
      exact even_iff_two_dvd.mp ((walk_even_length_iff_coloring_eq C p).mpr rfl)
    have h2dvd : 2 ∣ P.period v₀ := Kernel.dvd_period_iff.mpr heven
    rw [Kernel.isAperiodic_iff.mp hAp v₀] at h2dvd; exact absurd (Nat.dvd_one.mp h2dvd) (by decide)
  · intro hnb; by_contra hnAp
    exact hnb (isBipartite_of_not_isAperiodic G hconn
      (fun _ p _ ↦ (pow_randomSurferKernel_apply_singleton_pos_iff G hdeg p.length _ _).mpr
        ⟨p, rfl⟩) hnAp)

/-- Multi-step Doeblin minorization for the unweighted random surfer on a connected non-bipartite
finite graph. -/
theorem exists_isDoeblinMinorized_randomSurferKernel [Nontrivial V] (hconn : G.Connected)
    (hbip : ¬ G.IsBipartite) :
    ∃ (n₀ : ℕ) (ε : ℝ) (ν : Measure V),
      0 < n₀ ∧ 0 < ε ∧ IsProbabilityMeasure ν ∧
        IsDoeblinMinorized ((randomSurferKernel G hdeg) ^ n₀) ε ν := by
  have : Nonempty V := hconn.nonempty
  have := randomSurferKernel_isIrreducible_of_preconnected G hdeg hconn.preconnected
  exact exists_isDoeblinMinorized_of_isIrreducible_of_isAperiodic
    ((isAperiodic_randomSurferKernel_iff_not_isBipartite G hdeg hconn).mpr hbip)

/-- Uniform ergodicity of the unweighted random surfer on connected non-bipartite finite graphs. -/
theorem isUniformlyErgodic_randomSurferKernel [Nontrivial V] (hconn : G.Connected)
    (hbip : ¬ G.IsBipartite) (hsum : 0 < ∑ x : V, G.degree x) :
    IsUniformlyErgodic (randomSurferKernel G hdeg) (randomSurferPi G hsum) := by
  obtain ⟨n₀, ε, ν, hn₀, hε, _, hD⟩ :=
    exists_isDoeblinMinorized_randomSurferKernel G hdeg hconn hbip
  exact isUniformlyErgodic_of_isDoeblinMinorized hD hn₀ hε
    (invariant_randomSurferKernel G hdeg hsum)

/-! ### 3. Spectral Gap, `L²(π)` Self-Adjointness, and Non-Doubly-Stochastic Paw Graph -/

/-- Self-adjointness of the unweighted random surfer transition matrix in `L²(π)`. -/
theorem isSelfAdjoint_l2Inner_randomSurfer (hsum : 0 < ∑ x : V, G.degree x) (f g : V → ℝ) :
    surferL2Inner (measureVec (randomSurferPi G hsum))
        (kernelMatrix (randomSurferKernel G hdeg) *ᵥ f) g =
      surferL2Inner (measureVec (randomSurferPi G hsum))
        f (kernelMatrix (randomSurferKernel G hdeg) *ᵥ g) := by
  have hrev := kernelMatrix_reversible_eq (isReversible_randomSurferKernel G hdeg hsum)
  simp only [surferL2Inner, Matrix.mulVec, dotProduct]
  calc ∑ x, measureVec (randomSurferPi G hsum) x *
          ((∑ y, kernelMatrix (randomSurferKernel G hdeg) x y * f y) * g x)
      = ∑ x, ∑ y, (measureVec (randomSurferPi G hsum) x *
          kernelMatrix (randomSurferKernel G hdeg) x y) * (f y * g x) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y, ∑ x, measureVec (randomSurferPi G hsum) y *
          (f y * (kernelMatrix (randomSurferKernel G hdeg) y x * g x)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [hrev x _]; ring
    _ = ∑ y, measureVec (randomSurferPi G hsum) y *
          (f y * ∑ x, kernelMatrix (randomSurferKernel G hdeg) y x * g x) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- All complex eigenvalues of the unweighted random surfer transition matrix are real. -/
theorem im_eq_zero_of_mem_spectrum_randomSurfer [DecidableEq V] (hsum : 0 < ∑ x : V, G.degree x)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((kernelMatrix (randomSurferKernel G hdeg)).map Complex.ofReal)) :
    μ.im = 0 := by
  have hπ_pos : ∀ x : V, 0 < measureVec (randomSurferPi G hsum) x := fun x ↦ by
    rw [measureVec, randomSurferPi_real_apply_singleton]
    exact div_pos (Nat.cast_pos.mpr (hdeg x)) (by exact_mod_cast hsum)
  set P := kernelMatrix (randomSurferKernel G hdeg); set π := measureVec (randomSurferPi G hsum)
  set S : Matrix V V ℝ := fun x y ↦ √(π x) * P x y / √(π y)
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (symmKernelMatrix_isSymm (kernelMatrix_reversible_eq
      (isReversible_randomSurferKernel G hdeg hsum)) hπ_pos)
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [show P.map Complex.ofReal = P.map Complex.ofRealHom from rfl,
    Matrix.charpoly_map P Complex.ofRealHom, ← symmKernelMatrix_charpoly_eq P hπ_pos,
    hS_herm.charpoly_eq] at hroot
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, _, hi⟩ := hroot; rw [sub_eq_zero.mp hi]; simp

/-- Positivity of the spectral gap `γ = 1 - max_{μ ≠ 1} ‖μ‖` for the unweighted random surfer on
connected non-bipartite finite graphs (`sec-application-random-surfer.tex` L65–68). -/
theorem absSpectralGap_pos_randomSurfer [DecidableEq V] [Nontrivial V] (hconn : G.Connected)
    (hbip : ¬ G.IsBipartite) :
    0 < surferSpectralGap (kernelMatrix (randomSurferKernel G hdeg)) := by
  set P := kernelMatrix (randomSurferKernel G hdeg)
  have := randomSurferKernel_isIrreducible_of_preconnected G hdeg hconn.preconnected
  have hPrim : P.IsPrimitive := isPrimitive_kernelMatrix_of_isIrreducible_of_isAperiodic _
    ((isAperiodic_randomSurferKernel_iff_not_isBipartite G hdeg hconn).mpr hbip)
  set T : Set ℝ :=
    {r : ℝ | ∃ μ : ℂ, μ ∈ spectrum ℂ (P.map Complex.ofReal) ∧ μ ≠ 1 ∧ r = ‖μ‖}
  have hfin : T.Finite := ((P.map Complex.ofReal).finite_spectrum.image norm).subset
    fun _ ⟨μ, hμ, _, hr⟩ ↦ ⟨μ, hμ, hr.symm⟩
  rw [surferSpectralGap, sub_pos]
  by_cases hT : T.Nonempty
  · obtain ⟨r₀, ⟨μ₀, hμ₀, hne1, rfl⟩, hmax⟩ := hfin.exists_maximal hT
    exact (Real.sSup_le (fun r hr ↦ by by_contra! h; exact (hmax hr h.le).not_gt h)
      (norm_nonneg _)).trans_lt (hPrim.norm_lt_of_mem_spectrum (fun _ ↦ zero_lt_one)
        (kernelMatrix_mulVec_one _) hμ₀ (by simpa using hne1))
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    change sSup T < 1; rw [hT, Real.sSup_empty]; exact zero_lt_one

/-- Geometric `L²(π)` contraction per step: each step multiplies the `L²(π)` norm of a mean-zero
function by at most `1 - γ` (`sec-application-random-surfer.tex` L69). -/
theorem l2Inner_pow_mulVec_le_randomSurfer [DecidableEq V] [Nontrivial V] (hconn : G.Connected)
    (hbip : ¬ G.IsBipartite) (hsum : 0 < ∑ x : V, G.degree x) (t : ℕ) {f : V → ℝ}
    (hf : surferL2Inner (measureVec (randomSurferPi G hsum)) f (fun _ ↦ 1) = 0) :
    surferL2Inner (measureVec (randomSurferPi G hsum))
        (kernelMatrix (randomSurferKernel G hdeg) ^ t *ᵥ f)
        (kernelMatrix (randomSurferKernel G hdeg) ^ t *ᵥ f) ≤
      (1 - surferSpectralGap (kernelMatrix (randomSurferKernel G hdeg))) ^ (2 * t) *
        surferL2Inner (measureVec (randomSurferPi G hsum)) f f := by
  have := randomSurferKernel_isIrreducible_of_preconnected G hdeg hconn.preconnected
  have hPrim : (kernelMatrix (randomSurferKernel G hdeg)).IsPrimitive :=
    isPrimitive_kernelMatrix_of_isIrreducible_of_isAperiodic _
      ((isAperiodic_randomSurferKernel_iff_not_isBipartite G hdeg hconn).mpr hbip)
  have hπ_pos : ∀ x : V, 0 < measureVec (randomSurferPi G hsum) x := fun x ↦ by
    rw [measureVec, randomSurferPi_real_apply_singleton]
    exact div_pos (Nat.cast_pos.mpr (hdeg x)) (by exact_mod_cast hsum)
  exact l2Inner_pow_mulVec_le_of_reversible_primitive (kernelMatrix_mulVec_one _)
    (kernelMatrix_reversible_eq (isReversible_randomSurferKernel G hdeg hsum)) hπ_pos hPrim t hf

end UnweightedKernel

/-- Irreducibility of `randomSurferKernel` on any nontrivial connected finite graph. -/
theorem randomSurferKernel_isIrreducible_of_connected {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (randomSurferKernel G
      (fun x ↦ hconn.preconnected.degree_pos_of_nontrivial x)).IsIrreducible Measure.count :=
  randomSurferKernel_isIrreducible_of_preconnected G _ hconn.preconnected

section PawGraphCounterexample

/-- Explicit 4-vertex paw graph (`K₃` on `{0, 1, 2}` plus pendant edge `{2, 3}`), exhibiting a
connected non-bipartite graph whose random surfer kernel is not doubly stochastic. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with ⟨hi, hj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (i = 2 ∧ j = 3) ∨
    (i = 3 ∧ j = 2))))

theorem pawGraph_connected : pawGraph.Connected := by
  refine SimpleGraph.Connected.of_isUniversal (v := 2) fun w hw ↦ ?_
  fin_cases w <;> simp_all [pawGraph]

theorem pawGraph_not_isBipartite : ¬ pawGraph.IsBipartite := by
  rintro ⟨C⟩
  have h01 : (C 0 : ℕ) ≠ C 1 := Fin.val_ne_of_ne (C.valid (by decide))
  have h12 : (C 1 : ℕ) ≠ C 2 := Fin.val_ne_of_ne (C.valid (by decide))
  have h02 : (C 0 : ℕ) ≠ C 2 := Fin.val_ne_of_ne (C.valid (by decide))
  have hc0 := (C 0).isLt; have hc1 := (C 1).isLt; have hc2 := (C 2).isLt; omega

theorem pawGraph_degree_pos : ∀ x : Fin 4, 0 < pawGraph.degree x := fun x ↦ by
  fin_cases x <;> exact pawGraph_connected.preconnected.degree_pos_of_nontrivial _

private lemma pawGraph_degree_two : pawGraph.degree 2 = 3 := by
  have hset : pawGraph.neighborFinset 2 = {0, 1, 3} := by
    ext y; rw [SimpleGraph.mem_neighborFinset]; fin_cases y <;> decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]; decide

/-- The unweighted random surfer on `pawGraph` is not doubly stochastic
(`sec-application-random-surfer.tex` L62). -/
theorem not_isDoublyStochastic_randomSurferKernel_pawGraph :
    ¬ (randomSurferKernel pawGraph pawGraph_degree_pos).IsDoublyStochastic := by
  intro hds; have hcol := (Kernel.isDoublyStochastic_iff.mp hds) 3
  rw [tsum_fintype, Fin.sum_univ_four] at hcol
  have ⟨h0, h1, h2, h3⟩ : ¬ pawGraph.Adj 0 3 ∧ ¬ pawGraph.Adj 1 3 ∧ pawGraph.Adj 2 3 ∧
      ¬ pawGraph.Adj 3 3 := by decide
  rw [randomSurferKernel_apply_singleton_of_not_adj _ _ h0,
    randomSurferKernel_apply_singleton_of_not_adj _ _ h1,
    randomSurferKernel_apply_singleton_of_adj _ _ h2,
    randomSurferKernel_apply_singleton_of_not_adj _ _ h3,
    zero_add, zero_add, add_zero, pawGraph_degree_two] at hcol
  have hreal := congrArg ENNReal.toReal hcol
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hreal; norm_num at hreal

end PawGraphCounterexample

end UnweightedSurfer

/-! ### 4. Weighted Random Surfer Model -/

section WeightedSurfer

/-- Undirected positive-weight support graph of symmetric weights `w`:
`Adj x y ↔ x ≠ y ∧ 0 < w x y`. -/
def supportGraph {V : Type*} (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ 0 < w x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hw_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem supportGraph_adj {V : Type*} (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x)
    (x y : V) : (supportGraph w hw_symm).Adj x y ↔ x ≠ y ∧ 0 < w x y := Iff.rfl

section WeightedPi

variable {V : Type*} [MeasurableSpace V] [Fintype V] [Nonempty V]
  (w : V → V → ℝ) (hw_nn : ∀ x y, 0 ≤ w x y) (hrow : ∀ x, 0 < ∑ y, w x y)

/-- Stationary probability distribution `π(x) = (∑_y w(x, y)) / ∑_{a, b} w(a, b)` for the
weighted random surfer. -/
def weightedSurferPi : Measure V :=
  (PMF.ofFintype (fun x : V ↦ ENNReal.ofReal ((∑ y, w x y) / ∑ a, ∑ b, w a b)) (by
    have htot : 0 < ∑ a : V, ∑ b : V, w a b :=
      Finset.sum_pos (fun a _ ↦ hrow a) Finset.univ_nonempty
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      div_nonneg (Finset.sum_nonneg fun y _ ↦ hw_nn x y) htot.le),
      ← Finset.sum_div, div_self htot.ne', ENNReal.ofReal_one])).toMeasure

instance isProbabilityMeasure_weightedSurferPi :
    IsProbabilityMeasure (weightedSurferPi w hw_nn hrow) := by
  unfold weightedSurferPi; infer_instance

variable [MeasurableSingletonClass V]

@[simp]
theorem weightedSurferPi_apply_singleton (x : V) :
    weightedSurferPi w hw_nn hrow {x} = ENNReal.ofReal ((∑ y, w x y) / ∑ a, ∑ b, w a b) := by
  rw [weightedSurferPi, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.ofFintype_apply]

theorem weightedSurferPi_real_apply_singleton (x : V) :
    (weightedSurferPi w hw_nn hrow).real {x} = (∑ y, w x y) / ∑ a, ∑ b, w a b := by
  have htot : 0 < ∑ a : V, ∑ b : V, w a b := Finset.sum_pos (fun a _ ↦ hrow a) Finset.univ_nonempty
  rw [Measure.real, weightedSurferPi_apply_singleton,
    ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun y _ ↦ hw_nn x y) htot.le)]

end WeightedPi

section WeightedKernel

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V]
  (w : V → V → ℝ) (hw_nn : ∀ x y, 0 ≤ w x y) (hrow : ∀ x, 0 < ∑ y, w x y)

/-- Weighted random surfer transition kernel `P(y | x) = w(x, y) / ∑_z w(x, z)` for
nonnegative edge weights `w` with positive row sums. -/
def weightedSurferKernel : Kernel V V :=
  Kernel.ofPMF fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w x y / ∑ z, w x z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (hw_nn x y) (hrow x).le),
      ← Finset.sum_div, div_self (hrow x).ne', ENNReal.ofReal_one])

instance isMarkovKernel_weightedSurferKernel :
    IsMarkovKernel (weightedSurferKernel w hw_nn hrow) := by
  unfold weightedSurferKernel; infer_instance

@[simp]
theorem weightedSurferKernel_apply_singleton (x y : V) :
    weightedSurferKernel w hw_nn hrow x {y} = ENNReal.ofReal (w x y / ∑ z, w x z) := by
  rw [weightedSurferKernel, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply]

theorem weightedSurferKernel_real_apply_singleton (x y : V) :
    (weightedSurferKernel w hw_nn hrow x).real {y} = w x y / ∑ z, w x z := by
  rw [Measure.real, weightedSurferKernel_apply_singleton,
    ENNReal.toReal_ofReal (div_nonneg (hw_nn x y) (hrow x).le)]

/-- Detailed balance for the weighted random surfer with symmetric nonnegative weights. -/
theorem isReversible_weightedSurferKernel [Nonempty V] (hw_symm : ∀ x y, w x y = w y x) :
    (weightedSurferKernel w hw_nn hrow).IsReversible (weightedSurferPi w hw_nn hrow) := by
  rw [Kernel.isReversible_iff_singleton]; intro x y
  have htot : 0 < ∑ a : V, ∑ b : V, w a b := Finset.sum_pos (fun a _ ↦ hrow a) Finset.univ_nonempty
  rw [weightedSurferPi_apply_singleton, weightedSurferPi_apply_singleton,
    weightedSurferKernel_apply_singleton, weightedSurferKernel_apply_singleton,
    ← ENNReal.ofReal_mul (div_nonneg (Finset.sum_nonneg fun z _ ↦ hw_nn x z) htot.le),
    ← ENNReal.ofReal_mul (div_nonneg (Finset.sum_nonneg fun z _ ↦ hw_nn y z) htot.le)]
  congr 1; rw [hw_symm x y]; field_simp [(hrow x).ne', (hrow y).ne']

/-- Stationarity of `weightedSurferPi` under `weightedSurferKernel`. -/
theorem invariant_weightedSurferKernel [Nonempty V] (hw_symm : ∀ x y, w x y = w y x) :
    (weightedSurferKernel w hw_nn hrow).Invariant (weightedSurferPi w hw_nn hrow) :=
  (isReversible_weightedSurferKernel w hw_nn hrow hw_symm).invariant

/-- Any walk of length `p.length` in `supportGraph w` yields a positive `p.length`-step
transition probability under `weightedSurferKernel`. -/
theorem pow_weightedSurferKernel_apply_singleton_pos_of_walk (hw_symm : ∀ x y, w x y = w y x)
    {x y : V} (p : (supportGraph w hw_symm).Walk x y) :
    0 < ((weightedSurferKernel w hw_nn hrow) ^ p.length) x {y} := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.length_nil,
      show ((weightedSurferKernel w hw_nn hrow) ^ 0 : Kernel V V) = Kernel.id from rfl,
      Kernel.id_apply]; simp
  | @cons u v z hadj q ih =>
    rw [SimpleGraph.Walk.length_cons, show q.length + 1 = 1 + q.length by omega,
      Kernel.pow_add_apply_singleton (weightedSurferKernel w hw_nn hrow) 1 q.length u z,
      pow_one, tsum_fintype]
    have hstep : 0 < weightedSurferKernel w hw_nn hrow u {v} := by
      rw [weightedSurferKernel_apply_singleton, ENNReal.ofReal_pos]; exact div_pos hadj.2 (hrow u)
    exact lt_of_lt_of_le (ENNReal.mul_pos hstep.ne' ih.ne')
      (Finset.single_le_sum (f := fun b : V ↦ weightedSurferKernel w hw_nn hrow u {b} *
        ((weightedSurferKernel w hw_nn hrow) ^ q.length) b {z}) (fun _ _ ↦ bot_le)
        (Finset.mem_univ v))

/-- Irreducibility of `weightedSurferKernel` when `supportGraph w` is connected. -/
theorem weightedSurferKernel_isIrreducible_of_connected (hw_symm : ∀ x y, w x y = w y x)
    (hconn : (supportGraph w hw_symm).Connected) :
    (weightedSurferKernel w hw_nn hrow).IsIrreducible Measure.count := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ ?_
  obtain ⟨p⟩ := hconn x y
  exact (Kernel.reaches_def x y).mpr
    ⟨p.length, pow_weightedSurferKernel_apply_singleton_pos_of_walk w hw_nn hrow hw_symm p⟩

/-- Uniqueness of the stationary distribution `weightedSurferPi` when `supportGraph w` is
connected. -/
theorem eq_weightedSurferPi_of_invariant [Nonempty V] (hw_symm : ∀ x y, w x y = w y x)
    (hconn : (supportGraph w hw_symm).Connected) {μ : Measure V} [IsProbabilityMeasure μ]
    (hμ : (weightedSurferKernel w hw_nn hrow).Invariant μ) :
    μ = weightedSurferPi w hw_nn hrow := by
  have : (weightedSurferKernel w hw_nn hrow).IsIrreducible Measure.count :=
    weightedSurferKernel_isIrreducible_of_connected w hw_nn hrow hw_symm hconn
  exact hμ.eq_of_isProbabilityMeasure (invariant_weightedSurferKernel w hw_nn hrow hw_symm)

/-- Aperiodicity of `weightedSurferKernel` when `supportGraph w` is connected and either some
vertex carries a positive self-loop weight `w x x > 0` or `supportGraph w` is non-bipartite. -/
theorem weightedSurferKernel_isAperiodic_of_selfLoop_or_not_isBipartite
    (hw_symm : ∀ x y, w x y = w y x) (hconn : (supportGraph w hw_symm).Connected)
    (hap : (∃ x : V, 0 < w x x) ∨ ¬ (supportGraph w hw_symm).IsBipartite) :
    (weightedSurferKernel w hw_nn hrow).IsAperiodic := by
  have hirr : (weightedSurferKernel w hw_nn hrow).IsIrreducible Measure.count :=
    weightedSurferKernel_isIrreducible_of_connected w hw_nn hrow hw_symm hconn
  rcases hap with ⟨x, hxx⟩ | hnb
  · rw [Kernel.isAperiodic_iff_period_eq_one x]; apply Kernel.period_eq_one_of_pos_apply
    rw [weightedSurferKernel_apply_singleton, ENNReal.ofReal_pos]; exact div_pos hxx (hrow x)
  · have : Nontrivial V := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnb ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {u v} hadj ↦
        absurd (Subsingleton.elim u v) hadj.ne⟩
    by_contra hnAp
    exact hnb (isBipartite_of_not_isAperiodic (supportGraph w hw_symm) hconn
      (fun _ p _ ↦ pow_weightedSurferKernel_apply_singleton_pos_of_walk w hw_nn hrow hw_symm p)
      hnAp)

/-- Uniform ergodicity of the weighted random surfer on a connected support graph with either a
positive self-loop or non-bipartite topology. -/
theorem isUniformlyErgodic_weightedSurferKernel [Nonempty V] (hw_symm : ∀ x y, w x y = w y x)
    (hconn : (supportGraph w hw_symm).Connected)
    (hap : (∃ x : V, 0 < w x x) ∨ ¬ (supportGraph w hw_symm).IsBipartite) :
    IsUniformlyErgodic (weightedSurferKernel w hw_nn hrow) (weightedSurferPi w hw_nn hrow) := by
  have : (weightedSurferKernel w hw_nn hrow).IsIrreducible Measure.count :=
    weightedSurferKernel_isIrreducible_of_connected w hw_nn hrow hw_symm hconn
  obtain ⟨n₀, ε, ν, hn₀, hε, _, hD⟩ := exists_isDoeblinMinorized_of_isIrreducible_of_isAperiodic
    (weightedSurferKernel_isAperiodic_of_selfLoop_or_not_isBipartite w hw_nn hrow hw_symm hconn hap)
  exact isUniformlyErgodic_of_isDoeblinMinorized hD hn₀ hε
    (invariant_weightedSurferKernel w hw_nn hrow hw_symm)

end WeightedKernel

end WeightedSurfer

end Papers.arxiv_2610_04069
