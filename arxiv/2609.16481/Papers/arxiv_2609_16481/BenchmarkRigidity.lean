module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.BanachSubmanifold
public import Papers.arxiv_2609_16481.NodalC2
public import Papers.arxiv_2609_16481.SpectralMatching
public import Papers.arxiv_2609_16481.VariationalSelection

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Benchmark Rigidity and Near-Benchmark Selection (`arXiv:2609.16481`)

Benchmark inverse nodal optimization around constant potentials $q_0 \equiv c$ for the single
interior node $T_c = T_{1,2}(c)$ of the second radial eigenfunction, first-order Banach
asymptotics via the one-dimensional implicit function theorem, weak sequential compactness, and
Radon--Riesz convergence in $L^p_w(0, R)$ ($p > n / 2$), and local $C^2$ near-benchmark
uniqueness and spectral-matching rigidity in the Hilbert regime $p = 2$, $n \in \{2, 3\}$ under
standard Lean axioms, from Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse
nodal problems for singular weighted Sturm--Liouville equations: variational selection and
spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`).

## Main declarations

- **Benchmark definitions & regularity**: `benchmarkNode`, `benchmarkNode_eq_const`,
  `benchmarkNode_mem_Ioo`, `benchmarkDist`, `exists_benchmarkDist_attained`,
  `benchmarkDualGrad`, `benchmarkExtremal`, `BenchmarkC2Hypothesis`,
  `benchmarkC2Hypothesis_holds`.
- **Benchmark rigidity**: `thm_benchmark`.
- **First-order Banach asymptotics**:
  `exists_branch_benchmarkExtremal_near`, `tendsto_benchmarkDist_sub_div_nhdsNE`,
  `thm_banach_first_order`.
- **Near-benchmark Hilbert uniqueness**:
  `thm_near_global_unique`, `thm_near_global_unique_unconditional`.
- **Near-benchmark matching uniqueness**:
  `thm_near_matching_unique`, `thm_near_matching_unique_unconditional`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 6 (`\label{thm:benchmark}`, lines 1925--2408) and Section 7
(`\label{thm:near-matching-unique}`, lines 2706--2779). Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Benchmark Node, Distance, Dual Gradient, Extremal Direction, and `C²` Hypothesis -/

section BenchmarkDefs

private lemma one_lt_toReal_benchmark {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < p.toReal) : 1 < p.toReal := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma one_lt_benchmark {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : 1 < p :=
  (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (by simpa using one_lt_toReal_benchmark hn hpn)

/-- Canonical benchmark interior node `T_c = T_{1,2}(c)` of a constant potential `c`, realized
at `c = 0` and invariant across all constant potentials. -/
def benchmarkNode {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : ℝ :=
  nodalRadius hn hR hp hpn (Lp.const p (radialMeasure n R) 0) 2 ⟨0, by norm_num⟩

/-- Definitional formula for `benchmarkNode`. -/
theorem benchmarkNode_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    benchmarkNode hn hR hp hpn =
      nodalRadius hn hR hp hpn (Lp.const p (radialMeasure n R) 0) 2 ⟨0, by norm_num⟩ := by
  rw [benchmarkNode]

/-- Translation invariance: every constant potential `c` has the same first interior node
`T_{1,2}(c) = benchmarkNode`. -/
theorem benchmarkNode_eq_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    nodalRadius hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩ =
      benchmarkNode hn hR hp hpn := by
  rw [benchmarkNode_def, ← zero_add (Lp.const p (radialMeasure n R) c),
    nodalRadius_add_const, map_zero]

/-- The benchmark node `T_c` lies strictly inside `(0, R)`. -/
theorem benchmarkNode_mem_Ioo {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : benchmarkNode hn hR hp hpn ∈ Ioo 0 R := by
  rw [benchmarkNode_def]
  exact nodalRadius_mem_Ioo hn hR hp hpn (Lp.const p (radialMeasure n R) 0) 2 ⟨0, by norm_num⟩

/-- Benchmark variational distance `d_c(T^*) = inf {‖q - c‖_{p,w} : T_{1,2}(q) = T^*}`. -/
def benchmarkDist {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c Tstar : ℝ) : ℝ :=
  sInf ((fun q ↦ ‖q - Lp.const p (radialMeasure n R) c‖) ''
    singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar)

/-- Definitional formula for `benchmarkDist`. -/
theorem benchmarkDist_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c Tstar : ℝ) :
    benchmarkDist hn hR hp hpn c Tstar =
      sInf ((fun q ↦ ‖q - Lp.const p (radialMeasure n R) c‖) ''
        singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) := by
  rw [benchmarkDist]

/-- Nonnegativity of `benchmarkDist`. -/
theorem benchmarkDist_nonneg {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c Tstar : ℝ) :
    0 ≤ benchmarkDist hn hR hp hpn c Tstar := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [benchmarkDist_def]
  exact Real.sInf_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

/-- Upper bound `benchmarkDist ... c Tstar ≤ ‖q - c‖` for any admissible `q ∈ S_{1,2}(T^*)`. -/
theorem benchmarkDist_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {c Tstar : ℝ} {q : Lp ℝ p (radialMeasure n R)}
    (hq : q ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) :
    benchmarkDist hn hR hp hpn c Tstar ≤ ‖q - Lp.const p (radialMeasure n R) c‖ := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [benchmarkDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq, rfl⟩

/-- Any global minimizer `q` on `S_{1,2}(T^*)` attains `‖q - c‖ = benchmarkDist ... c Tstar`. -/
theorem eq_benchmarkDist_of_isMinOn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {c Tstar : ℝ}
    {q : Lp ℝ p (radialMeasure n R)}
    (hq : q ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar)
    (hmin : IsMinOn (fun x ↦ ‖x - Lp.const p (radialMeasure n R) c‖)
      (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) q) :
    ‖q - Lp.const p (radialMeasure n R) c‖ = benchmarkDist hn hR hp hpn c Tstar := by
  refine le_antisymm ?_ (benchmarkDist_le hn hR hp hpn hq)
  rw [benchmarkDist_def]
  exact le_csInf ⟨‖q - Lp.const p (radialMeasure n R) c‖, q, hq, rfl⟩
    fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hmin hx

/-- For every `T^* ∈ (0, R)`, `benchmarkDist ... c T^*` is attained by a global minimizer on
`S_{1,2}(T^*)`. -/
theorem exists_benchmarkDist_attained {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) {Tstar : ℝ} (hT : Tstar ∈ Ioo 0 R) :
    ∃ q_hat ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar,
      ‖q_hat - Lp.const p (radialMeasure n R) c‖ = benchmarkDist hn hR hp hpn c Tstar ∧
      IsMinOn (fun q ↦ ‖q - Lp.const p (radialMeasure n R) c‖)
        (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) q_hat := by
  obtain ⟨q_hat, hmem, hmin⟩ :=
    exists_minimizer_singleNodalLevelSet hn hR hp hpn (m := 2) ⟨0, by norm_num⟩ hT
      (Lp.const p (radialMeasure n R) c)
  exact ⟨q_hat, hmem, eq_benchmarkDist_of_isMinOn hn hR hp hpn hmem hmin, hmin⟩

/-- Benchmark dual nodal gradient `G = H_{1,2}(·; c) E_2(·; c)² ∈ L^{p†}_w(0, R)`. -/
def benchmarkDualGrad {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R) :=
  nodalGradLp hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩

/-- Definitional formula for `benchmarkDualGrad`. -/
theorem benchmarkDualGrad_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    benchmarkDualGrad hn hR hp hpn c =
      nodalGradLp hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩ := by
  rw [benchmarkDualGrad]

/-- Almost-everywhere formula for `benchmarkDualGrad`. -/
theorem benchmarkDualGrad_ae {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    (benchmarkDualGrad hn hR hp hpn c : ℝ → ℝ) =ᵐ[radialMeasure n R]
      fun r ↦ nodalKernel hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩ r *
        radialRep n R (by omega)
          (radialEigFun hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2) r ^ 2 := by
  rw [benchmarkDualGrad_def]
  exact nodalGradLp_ae hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩

/-- The benchmark dual nodal gradient `G` is nonzero in `L^{p†}_w(0, R)`. -/
theorem benchmarkDualGrad_ne_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    benchmarkDualGrad hn hR hp hpn c ≠ 0 := by
  rw [benchmarkDualGrad_def]
  exact nodalGradLp_ne_zero hn hR hp hpn (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩

/-- Fréchet derivative of `q ↦ T_{1,2}(q)` at the constant potential `c` expressed as pairing
with `benchmarkDualGrad`. -/
theorem fderiv_nodalRadius_const_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ)
    (h : Lp ℝ p (radialMeasure n R)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q 2 ⟨0, by norm_num⟩)
        (Lp.const p (radialMeasure n R) c) h =
      ∫ r, benchmarkDualGrad hn hR hp hpn c r * h r ∂(radialMeasure n R) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [benchmarkDualGrad_def]
  exact fderiv_nodalRadius_eq_integral_nodalGradLp hn hR hp hpn
    (Lp.const p (radialMeasure n R) c) 2 ⟨0, by norm_num⟩ h

/-- Unit-pairing Hölder extremal direction `Θ = dualExtremal G ∈ L^p_w(0, R)`. -/
def benchmarkExtremal {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) : Lp ℝ p (radialMeasure n R) :=
  dualExtremal (benchmarkDualGrad hn hR hp hpn c)

/-- Definitional formula for `benchmarkExtremal`. -/
theorem benchmarkExtremal_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    benchmarkExtremal hn hR hp hpn c = dualExtremal (benchmarkDualGrad hn hR hp hpn c) := by
  rw [benchmarkExtremal]

/-- Almost-everywhere sign-power representation of `benchmarkExtremal`. -/
theorem benchmarkExtremal_ae {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    (benchmarkExtremal hn hR hp hpn c : ℝ → ℝ) =ᵐ[radialMeasure n R] fun r ↦
      Real.sign (benchmarkDualGrad hn hR hp hpn c r) *
        |benchmarkDualGrad hn hR hp hpn c r| ^ (conjugateExp p.toReal - 1) /
        ‖benchmarkDualGrad hn hR hp hpn c‖ ^ conjugateExp p.toReal := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [benchmarkExtremal_def]
  exact dualExtremal_ae (one_lt_benchmark hn hp hpn) hp (benchmarkDualGrad_ne_zero hn hR hp hpn c)

/-- Unit pairing `∫ G Θ w = 1` for `benchmarkExtremal`. -/
@[simp]
theorem integral_benchmarkDualGrad_mul_benchmarkExtremal {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    ∫ r, benchmarkDualGrad hn hR hp hpn c r * benchmarkExtremal hn hR hp hpn c r
      ∂(radialMeasure n R) = 1 := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [benchmarkExtremal_def]
  exact integral_mul_dualExtremal (one_lt_benchmark hn hp hpn) hp
    (benchmarkDualGrad_ne_zero hn hR hp hpn c)

/-- Unit directional nodal derivative `D T_{1,2}(c)[Θ] = 1`. -/
theorem fderiv_nodalRadius_const_benchmarkExtremal {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q 2 ⟨0, by norm_num⟩)
        (Lp.const p (radialMeasure n R) c) (benchmarkExtremal hn hR hp hpn c) = 1 := by
  intro _
  rw [fderiv_nodalRadius_const_apply]
  exact integral_benchmarkDualGrad_mul_benchmarkExtremal hn hR hp hpn c

/-- Exact reciprocal norm `‖Θ‖_{p,w} = ‖G‖_{p†,w}⁻¹`. -/
theorem norm_benchmarkExtremal {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    ‖benchmarkExtremal hn hR hp hpn c‖ = ‖benchmarkDualGrad hn hR hp hpn c‖⁻¹ := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [benchmarkExtremal_def]
  exact norm_dualExtremal (one_lt_benchmark hn hp hpn) hp
    (benchmarkDualGrad_ne_zero hn hR hp hpn c)

/-- Local `C²` regularity hypothesis for the nodal map `q ↦ T_{1,2}(q)` on
`L²_w(0, R)` at the constant potential `c`. -/
def BenchmarkC2Hypothesis {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) : Prop :=
  ContDiffAt ℝ 2
    (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      nodalRadius hn hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩)
    (Lp.const 2 (radialMeasure n R) c)

/-- Definitional formula for `BenchmarkC2Hypothesis`. -/
theorem benchmarkC2Hypothesis_def {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    BenchmarkC2Hypothesis hn hR hpn c =
      ContDiffAt ℝ 2
        (fun q : Lp ℝ 2 (radialMeasure n R) ↦
          nodalRadius hn hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩)
        (Lp.const 2 (radialMeasure n R) c) := by
  rw [BenchmarkC2Hypothesis]

/-- Equivalence characterization for `BenchmarkC2Hypothesis`. -/
@[simp]
theorem benchmarkC2Hypothesis_iff {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    BenchmarkC2Hypothesis hn hR hpn c ↔
      ContDiffAt ℝ 2
        (fun q : Lp ℝ 2 (radialMeasure n R) ↦
          nodalRadius hn hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩)
        (Lp.const 2 (radialMeasure n R) c) := by
  rw [benchmarkC2Hypothesis_def]

/-- `BenchmarkC2Hypothesis` holds unconditionally in `L²_w(0, R)` when `n ∈ {2, 3}`
(`2 ≤ n` and `n / 2 < 2`). -/
theorem benchmarkC2Hypothesis_holds {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    BenchmarkC2Hypothesis hn hR hpn c := by
  rw [benchmarkC2Hypothesis_iff]
  exact contDiffAt_two_nodalRadius_two_L2 hn hR hpn (Lp.const 2 (radialMeasure n R) c)

end BenchmarkDefs

/-! ### 2. Benchmark Rigidity -/

section BenchmarkRigidity

/-- **Benchmark rigidity**:
- `(a)` If `T^* = T_c`, then `d_c(T^*) = 0` and `c` is the unique global minimizer on
  `S_{1,2}(T^*)`.
- `(b)` If `T^* ∈ (0, R)` and `T^* ≠ T_c`, then `d_c(T^*) > 0`, a minimizer exists, and every
  minimizer is nonconstant (differs from every constant potential) and satisfies the opposing-sign
  single-node Euler--Lagrange characterization of `thm_single_critical`.
- `(c)` For every `T^* ∈ (0, R)`, `S_{1,2}(T^*)` is invariant under all constant shifts
  `q ↦ q + a` and is infinite. -/
theorem thm_benchmark {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c Tstar : ℝ) :
    let T_c := benchmarkNode hn hR hp hpn
    let cLp := Lp.const p (radialMeasure n R) c
    let S := singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar
    (Tstar = T_c →
      benchmarkDist hn hR hp hpn c Tstar = 0 ∧
      (∃! q : Lp ℝ p (radialMeasure n R),
        q ∈ S ∧ IsMinOn (fun x ↦ ‖x - cLp‖) S q) ∧
      cLp ∈ S ∧ IsMinOn (fun x ↦ ‖x - cLp‖) S cLp) ∧
    (Tstar ∈ Ioo 0 R → Tstar ≠ T_c →
      0 < benchmarkDist hn hR hp hpn c Tstar ∧
      (∃ q_hat ∈ S, IsMinOn (fun x ↦ ‖x - cLp‖) S q_hat) ∧
      (∀ q_hat ∈ S, IsMinOn (fun x ↦ ‖x - cLp‖) S q_hat →
        (∀ a : ℝ, q_hat ≠ Lp.const p (radialMeasure n R) a) ∧
        let E_hat_fun := radialEigFun hn hR hp hpn q_hat 2
        let E_hat := radialRep n R (by omega) E_hat_fun
        let E_hat' := radialEigDerivRep n R (by omega) E_hat_fun
        let lam_hat := radialEigval hn hR hp hpn q_hat 2
        let IL := Ioo 0 Tstar
        let IR := Ioo Tstar R
        ∃ (hT : Tstar ∈ Ioo 0 R) (hE_T : E_hat Tstar = 0) (ε a b : ℝ) (U U' : ℝ → ℝ),
          (ε = -1 ∨ ε = 1) ∧ 0 < a ∧ 0 < b ∧
          (∀ r ∈ IL, U r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat r ∧
            U' r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat' r) ∧
          (∀ r ∈ IR, U r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat r ∧
            U' r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat' r) ∧
          (∀ᵐ r, r ∈ IL →
            q_hat r - cLp r = ε * a * |E_hat r| ^ (2 * conjugateExp p.toReal - 2) ∧
            q_hat r = cLp r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
          (∀ᵐ r, r ∈ IR →
            q_hat r - cLp r = -(ε * b * |E_hat r| ^ (2 * conjugateExp p.toReal - 2)) ∧
            q_hat r = cLp r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
          (∀ r ∈ IL, HasDerivAt U (U' r) r) ∧
          (∀ᵐ r, r ∈ IL → HasDerivAt (fun s ↦ radialWeight n s * U' s)
            (radialWeight n r * ((c - lam_hat) * U r +
              ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
          IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat ε (fun _ ↦ c) U U') IL ∧
          IsRadialCriticalSolOn n p.toReal lam_hat ε (fun _ ↦ c) (fun _ ↦ 0) IL U U' ∧
          (∀ r ∈ IR, HasDerivAt U (U' r) r) ∧
          (∀ᵐ r, r ∈ IR → HasDerivAt (fun s ↦ radialWeight n s * U' s)
            (radialWeight n r * ((c - lam_hat) * U r -
              ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
          IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat (-ε) (fun _ ↦ c) U U') IR ∧
          IsRadialCriticalSolOn n p.toReal lam_hat (-ε) (fun _ ↦ c) (fun _ ↦ 0) IR U U' ∧
          Tendsto (fun r ↦ radialWeight n r * U' r) (𝓝[>] 0) (𝓝 0) ∧
          U Tstar = 0 ∧ U R = 0 ∧
          (let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
           let uL := ballNodalRestrict (by omega) hT.1 hT.2.le E_hat_fun hE_T
           let uR := annulusNodalRestrict (by omega) hT.1 hT.2 le_rfl E_hat_fun hE_T
             (radialRep_R E_hat_fun)
           uL ≠ 0 ∧ IsWeakRadialEigenSol hn hT.1 hp hpn (radialRestrictMeasure hT.2.le q_hat)
             lam_hat uL ∧
           uR ≠ 0 ∧ ∀ v : AnnulusH10 Tstar R,
             annulusForm hT.1 hT.2 (radialRestrictLp hT.1.le le_rfl q_hat) uR v =
               lam_hat * ⟪annulusValL n Tstar R hT.1 hT.2 uR,
                 annulusValL n Tstar R hT.1 hT.2 v⟫_ℝ) ∧
          {r ∈ IL | U r = 0}.ncard = 0 ∧
          {r ∈ IR | U r = 0}.ncard = 0 ∧
          ∫ r in IL, U r ^ 2 * radialWeight n r = ∫ r in IR, U r ^ 2 * radialWeight n r ∧
          MemLp U (twoMulConjExp p) (radialMeasure n R))) ∧
    (Tstar ∈ Ioo 0 R →
      (∀ q ∈ S, ∀ a : ℝ, q + Lp.const p (radialMeasure n R) a ∈ S) ∧ S.Infinite) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := one_lt_benchmark hn hp hpn
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  intro T_c cLp S
  refine ⟨fun hTc ↦ ?_, fun hT hne ↦ ?_, fun hT ↦ ?_⟩
  · have hcLp_mem : cLp ∈ S := by
      rw [mem_singleNodalLevelSet_iff, hTc]
      exact benchmarkNode_eq_const hn hR hp hpn c
    have hcLp_min : IsMinOn (fun x ↦ ‖x - cLp‖) S cLp := fun x _ ↦ by
      dsimp only
      rw [sub_self, norm_zero]
      exact norm_nonneg _
    have hdist0 : benchmarkDist hn hR hp hpn c Tstar = 0 :=
      le_antisymm
        (by
          have hle := benchmarkDist_le hn hR hp hpn (c := c) hcLp_mem
          rwa [sub_self, norm_zero] at hle)
        (benchmarkDist_nonneg hn hR hp hpn c Tstar)
    have huniq : ∃! q : Lp ℝ p (radialMeasure n R),
        q ∈ S ∧ IsMinOn (fun x ↦ ‖x - cLp‖) S q := by
      refine ⟨cLp, ⟨hcLp_mem, hcLp_min⟩, fun q ⟨_, hq_min⟩ ↦ ?_⟩
      have hle : ‖q - cLp‖ ≤ ‖cLp - cLp‖ := hq_min hcLp_mem
      rw [sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact ⟨hdist0, huniq, hcLp_mem, hcLp_min⟩
  · have hnonconst : ∀ q ∈ S, ∀ a : ℝ, q ≠ Lp.const p (radialMeasure n R) a := by
      intro q hq a heq
      apply hne
      rw [← (mem_singleNodalLevelSet_iff hn hR hp hpn).mp hq, heq]
      exact benchmarkNode_eq_const hn hR hp hpn a
    obtain ⟨q₀, hq₀_mem, hq₀_dist, hq₀_min⟩ := exists_benchmarkDist_attained hn hR hp hpn c hT
    have hdist_pos : 0 < benchmarkDist hn hR hp hpn c Tstar := by
      rw [← hq₀_dist]
      exact norm_sub_pos_iff.mpr (hnonconst q₀ hq₀_mem c)
    refine ⟨hdist_pos, ⟨q₀, hq₀_mem, hq₀_min⟩, fun q_hat hq_mem hq_min ↦ ?_⟩
    have hq_all := hnonconst q_hat hq_mem
    obtain ⟨hT', hE_T, ε, a, b, U, U', hε, ha, hb, hUL, hUR, hrecL, hrecR,
        hL_d, hL_wd, _, hL_sol, hR_d, hR_wd, _, hR_sol, hbd, hUT, hUR0, hrest, hZL, hZR, hmass,
        hU⟩ :=
      thm_single_critical hn hR hp hpn ⟨0, by norm_num⟩ hq_mem (hq_all c) hq_min
    have hc_ae : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 R → cLp r = c :=
      ae_radialMeasure_iff.mp (Lp.coeFn_const p (radialMeasure n R) c)
    have hc_L : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 Tstar → cLp r = (fun _ ↦ c) r :=
      hc_ae.mono fun r hr hrI ↦ hr ⟨hrI.1, hrI.2.trans hT'.2⟩
    have hc_R : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo Tstar R → cLp r = (fun _ ↦ c) r :=
      hc_ae.mono fun r hr hrI ↦ hr ⟨hT'.1.trans hrI.1, hrI.2⟩
    have hw11_cL : IsLocalW11On (fun _ : ℝ ↦ c) (fun _ : ℝ ↦ 0) (Ioo 0 Tstar) :=
      isLocalW11On_of_hasDerivAt_continuousOn (fun r _ ↦ hasDerivAt_const r c) continuousOn_const
    have hw11_cR : IsLocalW11On (fun _ : ℝ ↦ c) (fun _ : ℝ ↦ 0) (Ioo Tstar R) :=
      isLocalW11On_of_hasDerivAt_continuousOn (fun r _ ↦ hasDerivAt_const r c) continuousOn_const
    have hL_sol' := hL_sol (fun _ ↦ c) (fun _ ↦ 0) hc_L hw11_cL
    have hR_sol' := hR_sol (fun _ ↦ c) (fun _ ↦ 0) hc_R hw11_cR
    refine ⟨hq_all, hT', hE_T, ε, a, b, U, U', hε, ha, hb, hUL, hUR, hrecL, hrecR, hL_d, ?_,
      hL_sol'.isLocalW11On_deriv, hL_sol', hR_d, ?_, hR_sol'.isLocalW11On_deriv, hR_sol',
      hbd, hUT, hUR0, hrest, by simpa using hZL, by simpa using hZR, hmass, hU⟩
    · filter_upwards [hL_wd, hc_L] with r hdr hc hrI
      rw [← hc hrI]
      exact hdr hrI
    · filter_upwards [hR_wd, hc_R] with r hdr hc hrI
      rw [← hc hrI]
      exact hdr hrI
  · have hshift : ∀ q ∈ S, ∀ a : ℝ, q + Lp.const p (radialMeasure n R) a ∈ S := by
      intro q hq a
      rw [mem_singleNodalLevelSet_iff, nodalRadius_add_const]
      exact (mem_singleNodalLevelSet_iff hn hR hp hpn).mp hq
    obtain ⟨q₀, hq₀⟩ := thm_nonempty_single hn (m := 2) le_rfl hR hp hpn ⟨0, by norm_num⟩ hT
    let φ : ℝ → Lp ℝ p (radialMeasure n R) := fun a ↦ q₀ + Lp.const p (radialMeasure n R) a
    have _ : NeZero (radialMeasure n R) := neZero_radialMeasure hR
    have hmeas_pos : 0 < (radialMeasure n R).real Set.univ := measureReal_univ_pos
    have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
      have hc0 : Lp.const p (radialMeasure n R) (a₁ - a₂) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact add_left_cancel heq
      have hnorm := congrArg norm hc0
      rw [Lp.norm_const' p (radialMeasure n R) (a₁ - a₂) hp0 hp, norm_zero,
        Real.norm_eq_abs, mul_eq_zero] at hnorm
      rcases hnorm with habs | hpow
      · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      · exfalso
        exact (Real.rpow_pos_of_pos hmeas_pos _).ne' hpow
    have hrange : Set.range φ ⊆ S := by
      rintro _ ⟨a, rfl⟩
      exact hshift q₀ hq₀ a
    exact ⟨hshift, (Set.infinite_range_of_injective hφ_inj).mono hrange⟩

end BenchmarkRigidity

/-! ### 3. First-Order Banach Asymptotics -/

section BanachFirstOrder

private lemma norm_sub_const_eq_benchmarkDist_eventually {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let T_c := benchmarkNode hn hR hp hpn
    let cLp := Lp.const p (radialMeasure n R) c
    let Θ := benchmarkExtremal hn hR hp hpn c
    ∃ s : ℝ → ℝ,
      s T_c = 0 ∧
      HasStrictDerivAt s 1 T_c ∧
      (∀ᶠ T in 𝓝 T_c,
        cLp + s T • Θ ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ T) ∧
      ((fun T ↦ s T - (T - T_c)) =o[𝓝 T_c] (fun T ↦ T - T_c)) ∧
      (∀ᶠ T in 𝓝 T_c,
        benchmarkDist hn hR hp hpn c T ≤ |s T| * ‖benchmarkDualGrad hn hR hp hpn c‖⁻¹) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  intro _ T_c cLp Θ
  let F : Lp ℝ p (radialMeasure n R) → ℝ := fun q ↦
    nodalRadius hn hR hp hpn q 2 ⟨0, by norm_num⟩
  let φ : ℝ → ℝ := fun t ↦ F (cLp + t • Θ)
  have hF_cd : ContDiffAt ℝ 1 F cLp :=
    contDiffAt_nodalRadius hn hR hp hpn 2 cLp ⟨0, by norm_num⟩
  have hF_fderiv : HasFDerivAt F (fderiv ℝ F cLp) cLp :=
    (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F cLp) cLp :=
    hF_cd.hasStrictFDerivAt hF_fderiv one_ne_zero
  have hγ_strict : HasStrictDerivAt (fun t : ℝ ↦ cLp + t • Θ) Θ 0 := by
    have h1 := ((hasStrictDerivAt_id (0 : ℝ)).smul_const Θ).const_add cLp
    rwa [one_smul] at h1
  have hφ_strict : HasStrictDerivAt φ 1 0 := by
    have hF0 : HasStrictFDerivAt F (fderiv ℝ F cLp) (cLp + (0 : ℝ) • Θ) := by
      rwa [zero_smul, add_zero]
    have hc := hF0.comp_hasStrictDerivAt 0 hγ_strict
    rwa [fderiv_nodalRadius_const_benchmarkExtremal hn hR hp hpn c] at hc
  let s : ℝ → ℝ := hφ_strict.localInverse φ 1 0 one_ne_zero
  have hφ0 : φ 0 = T_c := by
    simp only [φ, F, zero_smul, add_zero]
    exact benchmarkNode_eq_const hn hR hp hpn c
  have hs_Tc : s T_c = 0 := by
    rw [← hφ0]
    exact (hφ_strict.hasStrictFDerivAt_equiv one_ne_zero).localInverse_apply_image
  have hs_strict : HasStrictDerivAt s 1 T_c := by
    have hs1 := hφ_strict.to_localInverse one_ne_zero
    rwa [hφ0, inv_one] at hs1
  have hs_mem : ∀ᶠ T in 𝓝 T_c,
      cLp + s T • Θ ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ T := by
    have hright := hφ_strict.eventually_right_inverse one_ne_zero
    rw [hφ0] at hright
    exact hright.mono fun T hT ↦ (mem_singleNodalLevelSet_iff hn hR hp hpn).mpr hT
  have hs_o : (fun T ↦ s T - (T - T_c)) =o[𝓝 T_c] (fun T ↦ T - T_c) := by
    have ho := hasDerivAt_iff_isLittleO.mp hs_strict.hasDerivAt
    refine ho.congr' (Eventually.of_forall fun T ↦ ?_) EventuallyEq.rfl
    simp only [hs_Tc, sub_zero, smul_eq_mul, mul_one]
  have hs_dist : ∀ᶠ T in 𝓝 T_c,
      benchmarkDist hn hR hp hpn c T ≤ |s T| * ‖benchmarkDualGrad hn hR hp hpn c‖⁻¹ :=
    hs_mem.mono fun T hT ↦ by
      refine (benchmarkDist_le hn hR hp hpn hT).trans_eq ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_benchmarkExtremal]
  exact ⟨s, hs_Tc, hs_strict, hs_mem, hs_o, hs_dist⟩

/-- One-dimensional implicit-function branch along `Θ`: for `T` near `T_c`, there exists `s(T)`
satisfying `T_{1,2}(c + s(T) Θ) = T`, `s(T) = T - T_c + o(|T - T_c|)`, and the upper bound
`d_c(T) ≤ |s(T)| / ‖G‖`. -/
theorem exists_branch_benchmarkExtremal_near {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let T_c := benchmarkNode hn hR hp hpn
    let cLp := Lp.const p (radialMeasure n R) c
    let Θ := benchmarkExtremal hn hR hp hpn c
    ∃ s : ℝ → ℝ,
      s T_c = 0 ∧
      HasStrictDerivAt s 1 T_c ∧
      (∀ᶠ T in 𝓝 T_c,
        cLp + s T • Θ ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ T) ∧
      ((fun T ↦ s T - (T - T_c)) =o[𝓝 T_c] (fun T ↦ T - T_c)) ∧
      (∀ᶠ T in 𝓝 T_c,
        benchmarkDist hn hR hp hpn c T ≤ |s T| * ‖benchmarkDualGrad hn hR hp hpn c‖⁻¹) :=
  norm_sub_const_eq_benchmarkDist_eventually hn hR hp hpn c

/-- Continuous-parameter distance asymptotic as `T → T_c` (`T ≠ T_c`):
`d_c(T) = |T - T_c| / ‖G‖_{p†,w} + o(|T - T_c|)`. -/
theorem tendsto_benchmarkDist_sub_div_nhdsNE {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    let T_c := benchmarkNode hn hR hp hpn
    let G := benchmarkDualGrad hn hR hp hpn c
    Tendsto (fun T ↦ (benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖) / |T - T_c|)
      (𝓝[≠] T_c) (𝓝 0) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  intro T_c G
  let cLp := Lp.const p (radialMeasure n R) c
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr (benchmarkDualGrad_ne_zero hn hR hp hpn c)
  obtain ⟨s, _, _, _, hs_o, hs_dist⟩ := exists_branch_benchmarkExtremal_near hn hR hp hpn c
  let F : Lp ℝ p (radialMeasure n R) → ℝ := fun q ↦
    nodalRadius hn hR hp hpn q 2 ⟨0, by norm_num⟩
  let Df := fderiv ℝ F cLp
  have hF_fderiv : HasFDerivAt F Df cLp :=
    ((contDiffAt_nodalRadius hn hR hp hpn 2 cLp ⟨0, by norm_num⟩).differentiableAt
      one_ne_zero).hasFDerivAt
  have hF_Tc : F cLp = T_c := benchmarkNode_eq_const hn hR hp hpn c
  have hC0_dist : ∀ᶠ T in 𝓝 T_c, benchmarkDist hn hR hp hpn c T ≤ 2 * ‖G‖⁻¹ * |T - T_c| := by
    have hs_one := (Asymptotics.isLittleO_iff.mp hs_o) one_pos
    filter_upwards [hs_dist, hs_one] with T hdist hs1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hs1
    have hs_abs : |s T| ≤ 2 * |T - T_c| := by
      have htri := abs_sub_abs_le_abs_sub (s T) (T - T_c)
      linarith [abs_nonneg (T - T_c)]
    calc benchmarkDist hn hR hp hpn c T
        ≤ |s T| * ‖G‖⁻¹ := hdist
      _ ≤ (2 * |T - T_c|) * ‖G‖⁻¹ := mul_le_mul_of_nonneg_right hs_abs (inv_nonneg.mpr hG_pos.le)
      _ = 2 * ‖G‖⁻¹ * |T - T_c| := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C₀ : ℝ := 2 * ‖G‖⁻¹
  have hC₀_pos : 0 < C₀ := mul_pos two_pos (inv_pos.mpr hG_pos)
  let ε₁ : ℝ := ε * ‖G‖ / C₀
  have hε₁_pos : 0 < ε₁ := div_pos (mul_pos hε hG_pos) hC₀_pos
  have h_upper : ∀ᶠ T in 𝓝[≠] T_c,
      (benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖) / |T - T_c| < ε := by
    have ho_eps := (Asymptotics.isLittleO_iff.mp hs_o) (half_pos (mul_pos hε hG_pos))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs_dist,
      nhdsWithin_le_nhds ho_eps] with T hT_ne hdist hso
    have hT_abs_pos : 0 < |T - T_c| := abs_pos.mpr (sub_ne_zero.mpr hT_ne)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hso
    have hdiff : |s T| - |T - T_c| ≤ (ε * ‖G‖ / 2) * |T - T_c| :=
      (abs_sub_abs_le_abs_sub (s T) (T - T_c)).trans hso
    have hnum : benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖ ≤ (ε / 2) * |T - T_c| := by
      calc benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖
          ≤ (|s T| - |T - T_c|) * ‖G‖⁻¹ := by
            rw [sub_mul, ← div_eq_mul_inv]
            exact sub_le_sub_right hdist _
        _ ≤ ((ε * ‖G‖ / 2) * |T - T_c|) * ‖G‖⁻¹ :=
            mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr hG_pos.le)
        _ = (ε / 2) * |T - T_c| := by field_simp [hG_pos.ne']
    exact (div_lt_iff₀ hT_abs_pos).mpr (lt_of_le_of_lt hnum (by
      exact mul_lt_mul_of_pos_right (half_lt_self hε) hT_abs_pos))
  have h_lower : ∀ᶠ T in 𝓝[≠] T_c,
      -ε < (benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖) / |T - T_c| := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hF_fderiv))
        (half_pos hε₁_pos))
    have hT_Ioo : ∀ᶠ T in 𝓝 T_c, T ∈ Ioo 0 R :=
      isOpen_Ioo.mem_nhds (benchmarkNode_mem_Ioo hn hR hp hpn)
    have hT_small : ∀ᶠ T in 𝓝 T_c, |T - T_c| < δ / C₀ :=
      Metric.eventually_nhds_iff.mpr ⟨δ / C₀, div_pos hδ_pos hC₀_pos, fun T hT ↦ by
        rwa [Real.dist_eq] at hT⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hT_Ioo,
      nhdsWithin_le_nhds hC0_dist, nhdsWithin_le_nhds hT_small] with
      T hT_ne hT_mem hdist_le hT_sm
    have hT_abs_pos : 0 < |T - T_c| := abs_pos.mpr (sub_ne_zero.mpr hT_ne)
    obtain ⟨q_hat, hq_mem, hq_dist, _⟩ := exists_benchmarkDist_attained hn hR hp hpn c hT_mem
    have hq_norm_lt : ‖q_hat - cLp‖ < δ := by
      have h1 : ‖q_hat - cLp‖ ≤ C₀ * |T - T_c| := hq_dist.symm ▸ hdist_le
      have h2 : C₀ * |T - T_c| < δ := (lt_div_iff₀' hC₀_pos).mp hT_sm
      exact h1.trans_lt h2
    have hfo := hδ (by simpa [dist_eq_norm, sub_add_cancel] using hq_norm_lt)
    simp only [Real.norm_eq_abs] at hfo
    have hFq : F q_hat = T := (mem_singleNodalLevelSet_iff hn hR hp hpn).mp hq_mem
    rw [hFq, hF_Tc] at hfo
    have hDf_err : |(T - T_c) - Df (q_hat - cLp)| ≤ (ε₁ / 2) * (C₀ * |T - T_c|) :=
      hfo.trans (mul_le_mul_of_nonneg_left (hq_dist.symm ▸ hdist_le) (half_pos hε₁_pos).le)
    have hDf_eq : Df (q_hat - cLp) = ∫ r, G r * (q_hat - cLp) r ∂(radialMeasure n R) :=
      fderiv_nodalRadius_const_apply hn hR hp hpn c (q_hat - cLp)
    have hDf_holder : |Df (q_hat - cLp)| ≤ ‖G‖ * benchmarkDist hn hR hp hpn c T := by
      rw [hDf_eq, ← hq_dist]
      exact abs_integral_mul_le G (q_hat - cLp)
    have htri : |T - T_c| - |Df (q_hat - cLp)| ≤ |(T - T_c) - Df (q_hat - cLp)| :=
      abs_sub_abs_le_abs_sub (T - T_c) (Df (q_hat - cLp))
    have heps_id : (ε₁ / 2) * C₀ = ε * ‖G‖ / 2 := by
      dsimp only [ε₁]
      field_simp [hC₀_pos.ne']
    have hlow1 : (1 - ε * ‖G‖ / 2) * |T - T_c| ≤ ‖G‖ * benchmarkDist hn hR hp hpn c T := by
      rw [← mul_assoc, heps_id] at hDf_err
      rw [sub_mul, one_mul]
      linarith
    have hlow2 : -(ε / 2) * |T - T_c| ≤ benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖ := by
      have hdiv := (div_le_iff₀' hG_pos).mpr hlow1
      calc -(ε / 2) * |T - T_c|
          = (1 - ε * ‖G‖ / 2) * |T - T_c| / ‖G‖ - |T - T_c| / ‖G‖ := by
            field_simp [hG_pos.ne']
            ring
        _ ≤ benchmarkDist hn hR hp hpn c T - |T - T_c| / ‖G‖ := sub_le_sub_right hdiv _
    refine lt_of_lt_of_le (neg_lt_neg (half_lt_self hε)) ?_
    exact (le_div_iff₀ hT_abs_pos).mpr (by simpa only [neg_mul] using hlow2)
  filter_upwards [h_upper, h_lower] with T hup hlow
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hlow, hup⟩

/-- **First-order Banach asymptotics**: for any sequence
`T_j → T_c` (`T_j ≠ T_c`) and any sequence `q_j` of global minimizers of `‖q - c‖_{p,w}` on
`S_{1,2}(T_j)` (`p > n / 2`),
1. `d_c(T_j) = |T_j - T_c| / ‖G‖_{p†,w} + o(|T_j - T_c|)`, and
2. `(T_j - T_c)⁻¹ • (q_j - c) → Θ` strongly in `L^p_w(0, R)`. -/
theorem thm_banach_first_order {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) {T_seq : ℕ → ℝ}
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let T_c := benchmarkNode hn hR hp hpn
    let cLp := Lp.const p (radialMeasure n R) c
    let G := benchmarkDualGrad hn hR hp hpn c
    let Θ := benchmarkExtremal hn hR hp hpn c
    Tendsto T_seq atTop (𝓝 T_c) →
    (∀ j, T_seq j ≠ T_c) →
    (∀ j, q_seq j ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ (T_seq j)) →
    (∀ j, IsMinOn (fun q ↦ ‖q - cLp‖)
      (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ (T_seq j)) (q_seq j)) →
    Tendsto (fun j ↦ (benchmarkDist hn hR hp hpn c (T_seq j) - |T_seq j - T_c| / ‖G‖) /
        |T_seq j - T_c|) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (T_seq j - T_c)⁻¹ • (q_seq j - cLp)) atTop (𝓝 Θ) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := one_lt_benchmark hn hp hpn
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  intro _ T_c cLp G Θ hT_tend hT_ne hq_mem hq_min
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr (benchmarkDualGrad_ne_zero hn hR hp hpn c)
  have hdist_tend : Tendsto
      (fun j ↦ (benchmarkDist hn hR hp hpn c (T_seq j) - |T_seq j - T_c| / ‖G‖) /
        |T_seq j - T_c|) atTop (𝓝 0) :=
    (tendsto_benchmarkDist_sub_div_nhdsNE hn hR hp hpn c).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hT_tend, Eventually.of_forall hT_ne⟩)
  refine ⟨hdist_tend, ?_⟩
  let h_seq : ℕ → Lp ℝ p (radialMeasure n R) := fun j ↦ (T_seq j - T_c)⁻¹ • (q_seq j - cLp)
  have hnorm_eq : ∀ j, ‖h_seq j‖ - ‖G‖⁻¹ =
      (benchmarkDist hn hR hp hpn c (T_seq j) - |T_seq j - T_c| / ‖G‖) / |T_seq j - T_c| := by
    intro j
    have hδ_ne : T_seq j - T_c ≠ 0 := sub_ne_zero.mpr (hT_ne j)
    have hδ_abs : 0 < |T_seq j - T_c| := abs_pos.mpr hδ_ne
    have hq_dist := eq_benchmarkDist_of_isMinOn hn hR hp hpn (hq_mem j) (hq_min j)
    have hh_norm : ‖h_seq j‖ = benchmarkDist hn hR hp hpn c (T_seq j) / |T_seq j - T_c| := by
      dsimp only [h_seq]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, hq_dist, inv_mul_eq_div]
    rw [hh_norm]
    field_simp [hδ_abs.ne', hG_pos.ne']
  have hnorm_tend : Tendsto (fun j ↦ ‖h_seq j‖) atTop (𝓝 ‖G‖⁻¹) := by
    have h0 := hdist_tend.add_const (‖G‖⁻¹)
    rw [zero_add] at h0
    exact h0.congr fun j ↦ by rw [← hnorm_eq j]; ring
  have hnorm_tend_Θ : Tendsto (fun j ↦ ‖h_seq j‖) atTop (𝓝 ‖Θ‖) := by
    rwa [show ‖Θ‖ = ‖G‖⁻¹ from norm_benchmarkExtremal hn hR hp hpn c]
  have hbd : ∃ M : ℝ, ∀ j, ‖h_seq j‖ ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tend 1 one_pos
    let M0 : ℝ := ∑ j ∈ Finset.range N, ‖h_seq j‖
    refine ⟨max (‖G‖⁻¹ + 1) M0, fun j ↦ ?_⟩
    by_cases hj : j < N
    · have hle : ‖h_seq j‖ ≤ M0 :=
        Finset.single_le_sum (f := fun k ↦ ‖h_seq k‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hj)
      exact hle.trans (le_max_right _ _)
    · have hle := hN j (not_lt.mp hj)
      rw [Real.dist_eq, abs_lt] at hle
      have hle' : ‖h_seq j‖ ≤ ‖G‖⁻¹ + 1 := by linarith [hle.2]
      exact hle'.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbd
  have hM_nn : 0 ≤ M := (norm_nonneg (h_seq 0)).trans (hM 0)
  let F : Lp ℝ p (radialMeasure n R) → ℝ := fun q ↦
    nodalRadius hn hR hp hpn q 2 ⟨0, by norm_num⟩
  let Df := fderiv ℝ F cLp
  have hF_fderiv : HasFDerivAt F Df cLp :=
    ((contDiffAt_nodalRadius hn hR hp hpn 2 cLp ⟨0, by norm_num⟩).differentiableAt
      one_ne_zero).hasFDerivAt
  have hF_Tc : F cLp = T_c := benchmarkNode_eq_const hn hR hp hpn c
  have hpair_tend : Tendsto (fun j ↦ ∫ r, G r * h_seq j r ∂(radialMeasure n R)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε₁ : ℝ := ε / (M + 1)
    have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hF_fderiv)) hε₁_pos)
    have hT_sm : ∀ᶠ j in atTop, |T_seq j - T_c| < δ / (M + 1) := by
      have h0 := (Metric.tendsto_atTop.mp hT_tend) (δ / (M + 1)) (div_pos hδ_pos (by positivity))
      exact eventually_atTop.mpr <| h0.imp fun N hN j hj ↦ by
        simpa only [Real.dist_eq] using hN j hj
    refine hT_sm.mono fun j hj ↦ ?_
    have hδ_ne : T_seq j - T_c ≠ 0 := sub_ne_zero.mpr (hT_ne j)
    have hδ_abs : 0 < |T_seq j - T_c| := abs_pos.mpr hδ_ne
    have hq_norm_eq : ‖q_seq j - cLp‖ = |T_seq j - T_c| * ‖h_seq j‖ := by
      dsimp only [h_seq]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, ← mul_assoc, mul_inv_cancel₀ hδ_abs.ne', one_mul]
    have hq_norm_le : ‖q_seq j - cLp‖ ≤ M * |T_seq j - T_c| := by
      rw [hq_norm_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM j) (abs_nonneg _)
    have hq_dist_lt : dist (cLp + (q_seq j - cLp)) cLp < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      calc ‖q_seq j - cLp‖
          ≤ M * |T_seq j - T_c| := hq_norm_le
        _ ≤ (M + 1) * |T_seq j - T_c| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * (δ / (M + 1)) := mul_lt_mul_of_pos_left hj (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have hfo := hδ hq_dist_lt
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at hfo
    rw [add_sub_cancel] at hfo
    have hFq : F (q_seq j) = T_seq j := (mem_singleNodalLevelSet_iff hn hR hp hpn).mp (hq_mem j)
    rw [hFq, hF_Tc] at hfo
    have hDf_smul : Df (q_seq j - cLp) = (T_seq j - T_c) * Df (h_seq j) := by
      dsimp only [h_seq]
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul]
    rw [hDf_smul] at hfo
    have hDf_eq : Df (h_seq j) = ∫ r, G r * h_seq j r ∂(radialMeasure n R) :=
      fderiv_nodalRadius_const_apply hn hR hp hpn c (h_seq j)
    rw [← hDf_eq, Real.dist_eq, ← abs_neg, neg_sub]
    have hmul : |T_seq j - T_c| * |1 - Df (h_seq j)| < |T_seq j - T_c| * ε := by
      calc |T_seq j - T_c| * |1 - Df (h_seq j)|
          = |(T_seq j - T_c) - (T_seq j - T_c) * Df (h_seq j)| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ ε₁ * ‖q_seq j - cLp‖ := hfo
        _ ≤ ε₁ * (M * |T_seq j - T_c|) := mul_le_mul_of_nonneg_left hq_norm_le hε₁_pos.le
        _ < ε₁ * ((M + 1) * |T_seq j - T_c|) := by
            refine mul_lt_mul_of_pos_left ?_ hε₁_pos
            exact mul_lt_mul_of_pos_right (by linarith) hδ_abs
        _ = |T_seq j - T_c| * ε := by dsimp only [ε₁]; field_simp [show M + 1 ≠ 0 by positivity]
    exact lt_of_mul_lt_mul_left hmul (abs_nonneg _)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_far⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p (radialMeasure n R))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp1 hp
  have hcomp : IsCompact
      (closure (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) '' closedBall 0 M)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl isBounded_closedBall
  obtain ⟨h_lim, φ, hφ_mono, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (u := fun k ↦ h_seq (ψ k))
      fun k ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hM (ψ k)
  let σ : ℕ → ℕ := fun k ↦ ψ (φ k)
  have hσ_mono : StrictMono σ := hψ_mono.comp hφ_mono
  have hσ_tend : Tendsto σ atTop atTop := hσ_mono.tendsto_atTop
  have hint_lim : ∫ r, G r * h_lim r ∂(radialMeasure n R) = 1 := by
    let Gdual := Lp.toDual ℝ (radialMeasure n R) (ENNReal.conjExponent p) p G
    have hweak_G := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) Gdual
    have hweak_G' : Tendsto (fun k ↦ ∫ r, G r * h_seq (σ k) r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, G r * h_lim r ∂(radialMeasure n R))) := by
      simpa only [Gdual, Lp.toDual_apply] using hweak_G
    exact tendsto_nhds_unique hweak_G' (hpair_tend.comp hσ_tend)
  have hnorm_lim : ‖h_lim‖ ≤ ‖G‖⁻¹ := by
    by_cases hh0 : h_lim = 0
    · rw [hh0, norm_zero]
      exact inv_nonneg.mpr (norm_nonneg _)
    · obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector ℝ h_lim (norm_ne_zero_iff.mpr hh0)
      have hℓ_tend : Tendsto (fun k ↦ ℓ (h_seq (σ k))) atTop (𝓝 ‖h_lim‖) := by
        have hweak_ℓ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) ℓ
        rwa [hℓ_apply] at hweak_ℓ
      have hℓ_le : ∀ k, ℓ (h_seq (σ k)) ≤ ‖h_seq (σ k)‖ := fun k ↦ by
        calc ℓ (h_seq (σ k))
            ≤ ‖ℓ (h_seq (σ k))‖ := le_abs_self _
          _ ≤ ‖ℓ‖ * ‖h_seq (σ k)‖ := ℓ.le_opNorm _
          _ = ‖h_seq (σ k)‖ := by rw [hℓ_norm, one_mul]
      exact le_of_tendsto_of_tendsto' hℓ_tend (hnorm_tend.comp hσ_tend) hℓ_le
  have h_eq_Θ : h_lim = Θ :=
    eq_dualExtremal_of_integral_eq_one_and_norm_le hp1 hp
      (benchmarkDualGrad_ne_zero hn hR hp hpn c) hint_lim hnorm_lim
  have hstrong : Tendsto (fun k ↦ h_seq (σ k)) atTop (𝓝 Θ) := by
    refine tendsto_Lp_of_tendsto_weakSpace_of_tendsto_norm hp1 hp ?_
      (hnorm_tend_Θ.comp hσ_tend)
    rwa [← h_eq_Θ]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hstrong ε hε_pos
  exact (hψ_far (φ K)).not_gt (hK K le_rfl)

end BanachFirstOrder

/-! ### 4. Near-Benchmark Hilbert Global Uniqueness -/

section HilbertUniqueness

/-- Under `p = 2`, `conjTwoToTwo n R (benchmarkDualGrad ... c)` represents `D T_{1,2}(c)` via
the Riesz isomorphism `toDual ℝ (Lp ℝ 2 (radialMeasure n R))`. -/
theorem toDual_conjTwoToTwo_benchmarkDualGrad {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R))
        (conjTwoToTwo n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c)) =
      fderiv ℝ (fun q : Lp ℝ 2 (radialMeasure n R) ↦
        nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩)
        (Lp.const 2 (radialMeasure n R) c) := by
  ext h
  rw [InnerProductSpace.toDual_apply_apply, L2.inner_def, fderiv_nodalRadius_const_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [conjTwoToTwo_ae n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c)]
    with r hr
  simp only [RCLike.inner_apply, conj_trivial, hr, mul_comm]

/-- Riesz-gradient identification:
`conjTwoToTwo n R (benchmarkDualGrad ... c) = (toDual ℝ H).symm (fderiv ℝ T_{1,2} c)`. -/
theorem conjTwoToTwo_benchmarkDualGrad_eq_toDual_symm {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    conjTwoToTwo n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c) =
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R))).symm
        (fderiv ℝ (fun q : Lp ℝ 2 (radialMeasure n R) ↦
          nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩)
          (Lp.const 2 (radialMeasure n R) c)) := by
  rw [← toDual_conjTwoToTwo_benchmarkDualGrad hn2 hR hpn c,
    LinearIsometryEquiv.symm_apply_apply]

/-- The Hilbert benchmark Riesz gradient `g = conjTwoToTwo n R G` is nonzero. -/
theorem conjTwoToTwo_benchmarkDualGrad_ne_zero {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    conjTwoToTwo n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c) ≠ 0 := by
  rw [conjTwoToTwo_benchmarkDualGrad_eq_toDual_symm]
  simp only [ne_eq, EmbeddingLike.map_eq_zero_iff]
  exact fderiv_nodalRadius_ne_zero hn2 hR ENNReal.ofNat_ne_top hpn
    (Lp.const 2 (radialMeasure n R) c) 2 ⟨0, by norm_num⟩

/-- Norm preservation: `‖conjTwoToTwo n R G‖ = ‖G‖` in `L²_w(0, R)`. -/
theorem norm_conjTwoToTwo_benchmarkDualGrad {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    ‖conjTwoToTwo n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c)‖ =
      ‖benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c‖ := by
  let G := benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (conjTwoToTwo_ae n R G)]
  exact congrArg (fun p ↦ (eLpNorm (G : ℝ → ℝ) p (radialMeasure n R)).toReal)
    conjExponent_two_eq.symm

private lemma isMinOn_half_sq_iff_norm {E : Type*} [NormedAddCommGroup E] (q₀ : E) (S : Set E)
    {q : E} :
    IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - q₀‖ ^ 2) S q ↔ IsMinOn (fun x ↦ ‖x - q₀‖) S q := by
  rw [isMinOn_norm_iff_sq]
  constructor <;> intro h x hx
  · exact le_of_mul_le_mul_left (show (1 / 2 : ℝ) * ‖q - q₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - q₀‖ ^ 2
      from h hx) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (h hx) (by norm_num)

/-- **Near-benchmark global uniqueness**: in the Hilbert regime
`p = 2`, `n ∈ {2, 3}` (`2 ≤ n`, `n / 2 < 2`), assuming `BenchmarkC2Hypothesis`,
there exist `η > 0` and `C > 0` with `(T_c - η, T_c + η) ⊆ (0, R)` such that for every `T^*`
with `|T^* - T_c| < η`, the benchmark problem `min { (1/2) ‖q - c‖² : T_{1,2}(q) = T^* }` (and
equivalently `min { ‖q - c‖ : T_{1,2}(q) = T^* }`) admits a unique global minimizer `q_{T^*}`,
satisfying `‖q_{T^*} - (c + ((T^* - T_c) / ‖g‖²) • g)‖ ≤ C * |T^* - T_c|²`. -/
theorem thm_near_global_unique {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    (hC2 : BenchmarkC2Hypothesis hn2 hR hpn c) :
    let T_c := benchmarkNode hn2 hR ENNReal.ofNat_ne_top hpn
    let cLp := Lp.const 2 (radialMeasure n R) c
    let g := conjTwoToTwo n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c)
    ∃ η > 0, ∃ C > 0, 0 < T_c - η ∧ T_c + η < R ∧
      ∀ Tstar : ℝ, |Tstar - T_c| < η →
        Tstar ∈ Ioo 0 R ∧
        (∃! q_T : Lp ℝ 2 (radialMeasure n R),
          q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar ∧
          IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp‖ ^ 2)
            (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T) ∧
        (∃! q_T : Lp ℝ 2 (radialMeasure n R),
          q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar ∧
          IsMinOn (fun x ↦ ‖x - cLp‖)
            (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T) ∧
        (∀ q_T : Lp ℝ 2 (radialMeasure n R),
          q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar →
          IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp‖ ^ 2)
            (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T →
          ‖q_T - (cLp + ((Tstar - T_c) / ‖g‖ ^ 2) • g)‖ ≤ C * |Tstar - T_c| ^ 2) := by
  intro T_c cLp g
  let F : Lp ℝ 2 (radialMeasure n R) → ℝ := fun q ↦
    nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩
  have hF_c : F cLp = T_c := benchmarkNode_eq_const hn2 hR ENNReal.ofNat_ne_top hpn c
  have hT_c_mem : T_c ∈ Ioo 0 R := benchmarkNode_mem_Ioo hn2 hR ENNReal.ofNat_ne_top hpn
  have hC2' : ContDiffAt ℝ 2 F cLp := (benchmarkC2Hypothesis_iff hn2 hR hpn c).mp hC2
  have hg_ne : (InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R))).symm (fderiv ℝ F cLp) ≠
      0 := by
    rw [← conjTwoToTwo_benchmarkDualGrad_eq_toDual_symm hn2 hR hpn c]
    exact conjTwoToTwo_benchmarkDualGrad_ne_zero hn2 hR hpn c
  have hexist : ∀ᶠ τ in 𝓝 (F cLp), ∃ q ∈ {q : Lp ℝ 2 (radialMeasure n R) | F q = τ},
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp‖ ^ 2)
        {q : Lp ℝ 2 (radialMeasure n R) | F q = τ} q := by
    rw [hF_c]
    filter_upwards [isOpen_Ioo.mem_nhds hT_c_mem] with τ hτ
    obtain ⟨q, hq_mem, hq_min⟩ :=
      exists_minimizer_singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn (m := 2)
        ⟨0, by norm_num⟩ hτ cLp
    rw [singleNodalLevelSet_def] at hq_mem hq_min
    exact ⟨q, hq_mem, (isMinOn_half_sq_iff_norm cLp _).mpr hq_min⟩
  obtain ⟨η₀, hη₀_pos, C, hC_pos, hmain⟩ :=
    exists_unique_global_minimizer_near_of_contDiffAt_two hC2' hg_ne hexist
  let η : ℝ := min η₀ (min (T_c / 2) ((R - T_c) / 2))
  have hη_pos : 0 < η :=
    lt_min hη₀_pos (lt_min (half_pos hT_c_mem.1) (half_pos (sub_pos.mpr hT_c_mem.2)))
  have hη_le_η₀ : η ≤ η₀ := min_le_left _ _
  have hη_le_Tc : η ≤ T_c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_R : η ≤ (R - T_c) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlow : 0 < T_c - η := by linarith [hT_c_mem.1]
  have hhigh : T_c + η < R := by linarith [hT_c_mem.2]
  refine ⟨η, hη_pos, C, hC_pos, hlow, hhigh, fun Tstar hT_lt ↦ ?_⟩
  have hT_mem : Tstar ∈ Ioo 0 R := by
    rcases abs_lt.mp hT_lt with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hT_lt₀ : |Tstar - F cLp| < η₀ := by
    rw [hF_c]
    exact hT_lt.trans_le hη_le_η₀
  obtain ⟨huniq_sq, hquad⟩ := hmain Tstar hT_lt₀
  have hS_eq : singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar =
      {q : Lp ℝ 2 (radialMeasure n R) | F q = Tstar} :=
    singleNodalLevelSet_def hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar
  have huniq_sq' : ∃! q_T : Lp ℝ 2 (radialMeasure n R),
      q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar ∧
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp‖ ^ 2)
        (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T := by
    simpa only [hS_eq, Set.mem_ofPred_eq] using huniq_sq
  have huniq_norm : ∃! q_T : Lp ℝ 2 (radialMeasure n R),
      q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar ∧
      IsMinOn (fun x ↦ ‖x - cLp‖)
        (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T := by
    obtain ⟨q₀, ⟨hq₀_mem, hq₀_min⟩, hq₀_uniq⟩ := huniq_sq'
    refine ⟨q₀, ⟨hq₀_mem, (isMinOn_half_sq_iff_norm cLp _).mp hq₀_min⟩, ?_⟩
    intro q ⟨hq_mem, hq_min⟩
    exact hq₀_uniq q ⟨hq_mem, (isMinOn_half_sq_iff_norm cLp _).mpr hq_min⟩
  refine ⟨hT_mem, huniq_sq', huniq_norm, fun q_T hq_mem hq_min ↦ ?_⟩
  rw [hS_eq] at hq_mem hq_min
  have hquad' := hquad q_T hq_mem hq_min
  rwa [hF_c, ← conjTwoToTwo_benchmarkDualGrad_eq_toDual_symm hn2 hR hpn c] at hquad'

/-- Unconditional version of `thm_near_global_unique` in `L²_w(0, R)` (`n ∈ {2, 3}`),
discharging `BenchmarkC2Hypothesis` via `NodalC2.contDiffAt_two_nodalRadius_two_L2`. -/
theorem thm_near_global_unique_unconditional {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    let T_c := benchmarkNode hn2 hR ENNReal.ofNat_ne_top hpn
    let cLp := Lp.const 2 (radialMeasure n R) c
    let g := conjTwoToTwo n R (benchmarkDualGrad hn2 hR ENNReal.ofNat_ne_top hpn c)
    ∃ η > 0, ∃ C > 0, 0 < T_c - η ∧ T_c + η < R ∧
      ∀ Tstar : ℝ, |Tstar - T_c| < η →
        Tstar ∈ Ioo 0 R ∧
        (∃! q_T : Lp ℝ 2 (radialMeasure n R),
          q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar ∧
          IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp‖ ^ 2)
            (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T) ∧
        (∃! q_T : Lp ℝ 2 (radialMeasure n R),
          q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar ∧
          IsMinOn (fun x ↦ ‖x - cLp‖)
            (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T) ∧
        (∀ q_T : Lp ℝ 2 (radialMeasure n R),
          q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar →
          IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp‖ ^ 2)
            (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ Tstar) q_T →
          ‖q_T - (cLp + ((Tstar - T_c) / ‖g‖ ^ 2) • g)‖ ≤ C * |Tstar - T_c| ^ 2) :=
  thm_near_global_unique hn2 hR hpn c (benchmarkC2Hypothesis_holds hn2 hR hpn c)

end HilbertUniqueness

/-! ### 5. Near-Benchmark Spectral Matching Uniqueness -/

section NearMatchingUniqueness

private lemma nodalTwoLevelSet_eq_single {n : ℕ} {T R : ℝ} (hn2 : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) :
    nodalTwoLevelSet hn2 hpn hT0 hTR =
      singleNodalLevelSet hn2 (hT0.trans hTR) ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T := by
  ext q
  simp only [mem_nodalTwoLevelSet_iff, mem_singleNodalLevelSet_iff]

/-- **Near-benchmark spectral matching uniqueness**: in the
Hilbert regime `p = 2`, `n ∈ {2, 3}` (`2 ≤ n`, `n / 2 < 2`), assuming `BenchmarkC2Hypothesis`,
there exists `η > 0` with `(T_c - η, T_c + η) ⊆ (0, R)` such that for every
`T` satisfying `0 < |T - T_c| < η`:
1. The scalar matching functional `M_T(τ) = D_L(τ; T)² + D_R(τ; T)²` has a unique global
   minimizer `τ_T` over `ℝ`.
2. For this minimizing value `τ_T` and any one-sided extremals `q_L`, `q_R`
   (`lem_one_sided_extremals`), the glued potential `twoPiecePot hT0 hTR q_L q_R` equals the
   unique global minimizer `q_T` of `thm_near_global_unique`. -/
theorem thm_near_matching_unique {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    (hC2 : BenchmarkC2Hypothesis hn2 hR hpn c) :
    let T_c := benchmarkNode hn2 hR ENNReal.ofNat_ne_top hpn
    let cLp := Lp.const 2 (radialMeasure n R) c
    ∃ η > 0, 0 < T_c - η ∧ T_c + η < R ∧
      ∀ (T : ℝ), 0 < |T - T_c| → |T - T_c| < η →
        ∀ (hT0 : 0 < T) (hTR : T < R),
          (∃! tau : ℝ, IsMinOn (matchingFunctional hn2 hpn c hT0 hTR) Set.univ tau) ∧
          (∀ (tau : ℝ) (qL : Lp ℝ 2 (radialMeasure n T))
            (qR : Lp ℝ 2 (radialMeasureOn n T R)),
            IsMinOn (matchingFunctional hn2 hpn c hT0 hTR) Set.univ tau →
            qL ∈ leftEigLevelSet hn2 hT0 ENNReal.ofNat_ne_top hpn tau →
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
              (leftEigLevelSet hn2 hT0 ENNReal.ofNat_ne_top hpn tau) qL →
            qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR tau →
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
              (annulusEigLevelSet (p := 2) n hT0 hTR tau) qR →
            twoPiecePot hT0 hTR qL qR ∈
              singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T ∧
            IsMinOn (fun x ↦ ‖x - cLp‖)
              (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T)
              (twoPiecePot hT0 hTR qL qR) ∧
            (∀ q_T : Lp ℝ 2 (radialMeasure n R),
              q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T →
              IsMinOn (fun x ↦ ‖x - cLp‖)
                (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T) q_T →
              twoPiecePot hT0 hTR qL qR = q_T)) := by
  intro T_c cLp
  obtain ⟨η, hη_pos, _, _, hlow, hhigh, hnear⟩ := thm_near_global_unique hn2 hR hpn c hC2
  refine ⟨η, hη_pos, hlow, hhigh, fun T _ hT_lt hT0 hTR ↦ ?_⟩
  obtain ⟨_, _, ⟨q_T, ⟨hqT_mem, hqT_min⟩, hqT_uniq⟩, _⟩ := hnear T hT_lt
  have hS_eq : nodalTwoLevelSet hn2 hpn hT0 hTR =
      singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T :=
    nodalTwoLevelSet_eq_single hn2 hT0 hTR hpn
  have hqT_mem2 : q_T ∈ nodalTwoLevelSet hn2 hpn hT0 hTR := hS_eq ▸ hqT_mem
  have hqT_min2 : IsMinOn (fun x ↦ ‖x - cLp‖) (nodalTwoLevelSet hn2 hpn hT0 hTR) q_T :=
    hS_eq ▸ hqT_min
  let τ_T : ℝ :=
    radialFirstEig hn2 hT0 ENNReal.ofNat_ne_top hpn (radialRestrictMeasure hTR.le q_T)
  have hτT_min : IsMinOn (matchingFunctional hn2 hpn c hT0 hTR) Set.univ τ_T :=
    ((isMinOn_nodalTwoLevelSet_iff hn2 hT0 hTR hpn c hqT_mem2).mp hqT_min2).1
  have huniq_tau : ∃! tau : ℝ, IsMinOn (matchingFunctional hn2 hpn c hT0 hTR) Set.univ tau := by
    refine ⟨τ_T, hτT_min, fun τ hτ_min ↦ ?_⟩
    obtain ⟨_, ⟨qL, hqL_mem, _, hqL_min⟩, _, ⟨qR, hqR_mem, _, hqR_min⟩⟩ :=
      lem_one_sided_extremals hn2 hT0 hTR hpn c τ
    obtain ⟨hmem_glued, hmin_glued⟩ :=
      isMinOn_twoPiecePot_of_one_sided hn2 hT0 hTR hpn c hτ_min hqL_mem hqL_min hqR_mem hqR_min
    have hglued_eq : twoPiecePot hT0 hTR qL qR = q_T :=
      hqT_uniq _ ⟨hS_eq ▸ hmem_glued, hS_eq ▸ hmin_glued⟩
    have hqL_eq : qL = radialRestrictMeasure hTR.le q_T := by
      rw [← hglued_eq, radialRestrictMeasure_twoPiecePot]
    have hτ_eq : radialFirstEig hn2 hT0 ENNReal.ofNat_ne_top hpn qL = τ :=
      (mem_leftEigLevelSet_iff hn2 hT0 ENNReal.ofNat_ne_top hpn).mp hqL_mem
    rw [← hτ_eq, hqL_eq]
  refine ⟨huniq_tau, fun tau qL qR htau_min hqL_mem hqL_min hqR_mem hqR_min ↦ ?_⟩
  obtain ⟨hmem_glued, hmin_glued⟩ :=
    isMinOn_twoPiecePot_of_one_sided hn2 hT0 hTR hpn c htau_min hqL_mem hqL_min hqR_mem hqR_min
  have hmem' : twoPiecePot hT0 hTR qL qR ∈
      singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T :=
    hS_eq ▸ hmem_glued
  have hmin' : IsMinOn (fun x ↦ ‖x - cLp‖)
      (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T)
      (twoPiecePot hT0 hTR qL qR) :=
    hS_eq ▸ hmin_glued
  refine ⟨hmem', hmin', fun q_T' hqT'_mem hqT'_min ↦ ?_⟩
  exact (hqT_uniq _ ⟨hmem', hmin'⟩).trans (hqT_uniq _ ⟨hqT'_mem, hqT'_min⟩).symm

/-- Unconditional version of `thm_near_matching_unique` in `L²_w(0, R)` (`n ∈ {2, 3}`),
discharging `BenchmarkC2Hypothesis` via `NodalC2.contDiffAt_two_nodalRadius_two_L2`. -/
theorem thm_near_matching_unique_unconditional {n : ℕ} {R : ℝ} (hn2 : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    let T_c := benchmarkNode hn2 hR ENNReal.ofNat_ne_top hpn
    let cLp := Lp.const 2 (radialMeasure n R) c
    ∃ η > 0, 0 < T_c - η ∧ T_c + η < R ∧
      ∀ (T : ℝ), 0 < |T - T_c| → |T - T_c| < η →
        ∀ (hT0 : 0 < T) (hTR : T < R),
          (∃! tau : ℝ, IsMinOn (matchingFunctional hn2 hpn c hT0 hTR) Set.univ tau) ∧
          (∀ (tau : ℝ) (qL : Lp ℝ 2 (radialMeasure n T))
            (qR : Lp ℝ 2 (radialMeasureOn n T R)),
            IsMinOn (matchingFunctional hn2 hpn c hT0 hTR) Set.univ tau →
            qL ∈ leftEigLevelSet hn2 hT0 ENNReal.ofNat_ne_top hpn tau →
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
              (leftEigLevelSet hn2 hT0 ENNReal.ofNat_ne_top hpn tau) qL →
            qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR tau →
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
              (annulusEigLevelSet (p := 2) n hT0 hTR tau) qR →
            twoPiecePot hT0 hTR qL qR ∈
              singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T ∧
            IsMinOn (fun x ↦ ‖x - cLp‖)
              (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T)
              (twoPiecePot hT0 hTR qL qR) ∧
            (∀ q_T : Lp ℝ 2 (radialMeasure n R),
              q_T ∈ singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T →
              IsMinOn (fun x ↦ ‖x - cLp‖)
                (singleNodalLevelSet hn2 hR ENNReal.ofNat_ne_top hpn 2 ⟨0, by norm_num⟩ T) q_T →
              twoPiecePot hT0 hTR qL qR = q_T)) :=
  thm_near_matching_unique hn2 hR hpn c (benchmarkC2Hypothesis_holds hn2 hR hpn c)

end NearMatchingUniqueness

end Papers.arxiv_2609_16481

end
