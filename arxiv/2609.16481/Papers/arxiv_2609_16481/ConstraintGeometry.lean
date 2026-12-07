module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Papers.arxiv_2609_16481.BanachLagrange
public import Papers.arxiv_2609_16481.BanachSubmanifold
public import Papers.arxiv_2609_16481.NodalCalculus
public import Papers.arxiv_2609_16481.SubintervalGluing
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import Papers.arxiv_2609_16481.SubintervalSpaces

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Papers.arxiv_2609_16481.SpectralMatching
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Realization and Geometry of Finite Radial Nodal Constraints (`arXiv:2609.16481`)

Admissibility realization, submanifold geometry, and non-uniqueness of finite radial nodal
constraint sets in $L^p_w(0, R)$ ($p > n / 2$) under standard Lean axioms, from Zhibo Cheng,
Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted
Sturm--Liouville equations: variational selection and spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`).

## Main declarations

- **Nodal constraint sets, finite nodal maps, and regular points**:
  `fullNodalLevelSet`, `singleNodalLevelSet`, `finiteNodalMap`, `finiteNodalLevelSet`,
  `IsRegularNodalPoint`.
- **Constructive realization**:
  `exists_piecewiseConst_mem_fullNodalLevelSet`, `thm_nonempty_full`,
  `nonempty_fullNodalLevelSet`, `thm_nonempty_single`.
- **Linear independence and surjectivity**:
  `linearIndependent_fderiv_nodalRadius`, `surjective_fderiv_nodalVec`,
  `fderiv_nodalRadius_ne_zero`.
- **Banach submanifold structure**:
  `exists_isManifold_fullNodalLevelSet`, `exists_isManifold_singleNodalLevelSet`.
- **Global and local non-uniqueness**:
  `finiteNodalMap_add_const`, `mem_finiteNodalLevelSet_add_const`, `thm_global_nonunique`,
  `const_mem_ker_fderiv_finiteNodalMap`, `thm_local_nonunique`, `cor_single_local_nonunique`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 3 (`\label{thm:nonempty-full}`, Definition of regular point,
lines 1365--1641).
Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### 1. Nodal Constraint Sets, Finite Nodal Maps, and Regular Points -/

section Definitions

/-- Full nodal constraint level set `S^{(m)}_\tau = {q ∈ L^p_w(0, R) : T_m(q) = \tau}`. -/
def fullNodalLevelSet {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (tau : Fin (m - 1) → ℝ) :
    Set (Lp ℝ p (radialMeasure n R)) :=
  {q | nodalVec hn hR hp hpn q m = tau}

/-- Definitional formula for `fullNodalLevelSet`. -/
theorem fullNodalLevelSet_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (tau : Fin (m - 1) → ℝ) :
    fullNodalLevelSet hn hR hp hpn m tau = {q | nodalVec hn hR hp hpn q m = tau} := by
  rw [fullNodalLevelSet]

/-- Membership characterization for `fullNodalLevelSet`. -/
@[simp]
theorem mem_fullNodalLevelSet_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {m : ℕ} {tau : Fin (m - 1) → ℝ}
    {q : Lp ℝ p (radialMeasure n R)} :
    q ∈ fullNodalLevelSet hn hR hp hpn m tau ↔ nodalVec hn hR hp hpn q m = tau := by
  rw [fullNodalLevelSet_def]; rfl

/-- Single-node constraint level set `S_{j,m}(T^*) = {q ∈ L^p_w(0, R) : T_{j,m}(q) = T^*}`. -/
def singleNodalLevelSet {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (j : Fin (m - 1)) (Tstar : ℝ) :
    Set (Lp ℝ p (radialMeasure n R)) :=
  {q | nodalRadius hn hR hp hpn q m j = Tstar}

/-- Definitional formula for `singleNodalLevelSet`. -/
theorem singleNodalLevelSet_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (j : Fin (m - 1)) (Tstar : ℝ) :
    singleNodalLevelSet hn hR hp hpn m j Tstar =
      {q | nodalRadius hn hR hp hpn q m j = Tstar} := by
  rw [singleNodalLevelSet]

/-- Membership characterization for `singleNodalLevelSet`. -/
@[simp]
theorem mem_singleNodalLevelSet_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {m : ℕ} {j : Fin (m - 1)} {Tstar : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} :
    q ∈ singleNodalLevelSet hn hR hp hpn m j Tstar ↔
      nodalRadius hn hR hp hpn q m j = Tstar := by
  rw [singleNodalLevelSet_def]; rfl

/-- Finite nodal map `T_I(q) = (T_{j_1,m_1}(q), ..., T_{j_N,m_N}(q))` for a finite family
`I : Fin N → Σ m : ℕ, Fin (m - 1)` of admissible nodal indices. -/
def finiteNodalMap {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1))
    (q : Lp ℝ p (radialMeasure n R)) : Fin N → ℝ :=
  fun l ↦ nodalRadius hn hR hp hpn q (I l).1 (I l).2

/-- Definitional formula for `finiteNodalMap`. -/
theorem finiteNodalMap_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1))
    (q : Lp ℝ p (radialMeasure n R)) :
    finiteNodalMap hn hR hp hpn I q = fun l ↦ nodalRadius hn hR hp hpn q (I l).1 (I l).2 := by
  ext l; rw [finiteNodalMap]

/-- Component evaluation of `finiteNodalMap`. -/
@[simp, grind =]
theorem finiteNodalMap_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1))
    (q : Lp ℝ p (radialMeasure n R)) (l : Fin N) :
    finiteNodalMap hn hR hp hpn I q l = nodalRadius hn hR hp hpn q (I l).1 (I l).2 := by
  rw [finiteNodalMap_def]

/-- Finite nodal constraint set `S_I(\tau) = {q ∈ L^p_w(0, R) : T_I(q) = \tau}`. -/
def finiteNodalLevelSet {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1))
    (tau : Fin N → ℝ) : Set (Lp ℝ p (radialMeasure n R)) :=
  {q | finiteNodalMap hn hR hp hpn I q = tau}

/-- Definitional formula for `finiteNodalLevelSet`. -/
theorem finiteNodalLevelSet_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (tau : Fin N → ℝ) :
    finiteNodalLevelSet hn hR hp hpn I tau = {q | finiteNodalMap hn hR hp hpn I q = tau} := by
  rw [finiteNodalLevelSet]

/-- Membership characterization for `finiteNodalLevelSet`. -/
@[simp]
theorem mem_finiteNodalLevelSet_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    {I : Fin N → Σ m : ℕ, Fin (m - 1)} {tau : Fin N → ℝ} {q : Lp ℝ p (radialMeasure n R)} :
    q ∈ finiteNodalLevelSet hn hR hp hpn I tau ↔
      finiteNodalMap hn hR hp hpn I q = tau := by
  rw [finiteNodalLevelSet_def]; rfl

/-- Regular point for `T_I`: `q` is regular if `D T_I(q) : L^p_w(0, R) → \mathbb{R}^N` is
surjective. -/
def IsRegularNodalPoint {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1))
    (q : Lp ℝ p (radialMeasure n R)) : Prop :=
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  Function.Surjective (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q)

/-- Definitional formula for `IsRegularNodalPoint`. -/
theorem isRegularNodalPoint_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (q : Lp ℝ p (radialMeasure n R)) :
    IsRegularNodalPoint hn hR hp hpn I q =
      (let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
       Function.Surjective (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q)) := by
  rw [IsRegularNodalPoint]

/-- Equivalence characterization for `IsRegularNodalPoint` when `[Fact (1 ≤ p)]` is in scope.
-/
@[simp]
theorem isRegularNodalPoint_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (q : Lp ℝ p (radialMeasure n R)) :
    IsRegularNodalPoint hn hR hp hpn I q ↔
      Function.Surjective (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q) := by
  rw [isRegularNodalPoint_def]

/-- Local `C¹` regularity of `finiteNodalMap` at any `q₀`. -/
theorem contDiffAt_finiteNodalMap {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (q₀ : Lp ℝ p (radialMeasure n R)) :
    ContDiffAt ℝ 1 (finiteNodalMap hn hR hp hpn I) q₀ := by
  have hfun : finiteNodalMap hn hR hp hpn I =
      fun q l ↦ nodalRadius hn hR hp hpn q (I l).1 (I l).2 := by
    ext q l; simp
  rw [hfun]
  exact contDiffAt_pi.mpr fun l ↦ contDiffAt_nodalRadius hn hR hp hpn (I l).1 q₀ (I l).2

/-- Global `C¹` regularity of `finiteNodalMap`. -/
theorem contDiff_one_finiteNodalMap {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) :
    ContDiff ℝ 1 (finiteNodalMap hn hR hp hpn I) :=
  contDiff_iff_contDiffAt.mpr fun q ↦ contDiffAt_finiteNodalMap hn hR hp hpn I q

/-- Componentwise evaluation of the Fréchet derivative of `finiteNodalMap`. -/
theorem fderiv_finiteNodalMap_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (q h : Lp ℝ p (radialMeasure n R)) (l : Fin N) :
    fderiv ℝ (finiteNodalMap hn hR hp hpn I) q h l =
      fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' (I l).1 (I l).2) q h := by
  have hcomp : (fun q' ↦ nodalRadius hn hR hp hpn q' (I l).1 (I l).2) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) l) ∘
        (finiteNodalMap hn hR hp hpn I) := by
    ext q'; simp
  have hd : HasFDerivAt (finiteNodalMap hn hR hp hpn I)
      (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q) q :=
    ((contDiffAt_finiteNodalMap hn hR hp hpn I q).differentiableAt one_ne_zero).hasFDerivAt
  have hpi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) l).hasFDerivAt.comp q
    hd).fderiv
  rw [← hcomp] at hpi
  exact congrArg (fun L : Lp ℝ p (radialMeasure n R) →L[ℝ] ℝ ↦ L h) hpi.symm

end Definitions

/-! ### 2. Constructive Realization of Finite Nodal Constraints -/

section Realization

private lemma indicator_const_ae_on_ball {n : ℕ} {R b : ℝ} {p : ℝ≥0∞} (hbR : b ≤ R) (c : ℝ)
    (qL : Lp ℝ p (radialMeasure n b))
    (hqL : (qL : ℝ → ℝ) =ᵐ[radialMeasure n b] fun _ ↦ c) :
    (Ioo 0 b).indicator (qL : ℝ → ℝ) =ᵐ[radialMeasure n R] (Ioo 0 b).indicator (fun _ ↦ c) := by
  have hrest : (qL : ℝ → ℝ) =ᵐ[(radialMeasure n R).restrict (Ioo 0 b)] fun _ ↦ c := by
    rwa [← radialMeasureOn_eq_restrict_radialMeasure le_rfl hbR, ← radialMeasure_def]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hrest] with r hr
  by_cases hrI : r ∈ Ioo 0 b
  · simp only [indicator_of_mem hrI]; exact hr hrI
  · simp only [indicator_of_notMem hrI]

private lemma indicator_const_ae_on_annulus {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} (ha : 0 ≤ a)
    (hbR : b ≤ R) (c : ℝ) (qA : Lp ℝ p (radialMeasureOn n a b))
    (hqA : (qA : ℝ → ℝ) =ᵐ[radialMeasureOn n a b] fun _ ↦ c) :
    (Ioo a b).indicator (qA : ℝ → ℝ) =ᵐ[radialMeasure n R] (Ioo a b).indicator (fun _ ↦ c) := by
  have hrest : (qA : ℝ → ℝ) =ᵐ[(radialMeasure n R).restrict (Ioo a b)] fun _ ↦ c := by
    rwa [← radialMeasureOn_eq_restrict_radialMeasure ha hbR]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hrest] with r hr
  by_cases hrI : r ∈ Ioo a b
  · simp only [indicator_of_mem hrI]; exact hr hrI
  · simp only [indicator_of_notMem hrI]

/-- Explicit piecewise-constant `L^\infty` potential realizing `(tau, lamStar)` for any `m ≥ 2`,
`tau ∈ admissibleNodalSet R (m - 1)`, and target eigenvalue `lamStar : ℝ`. -/
theorem exists_piecewiseConst_mem_fullNodalLevelSet {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hm : 2 ≤ m) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {tau : Fin (m - 1) → ℝ} (htau : tau ∈ admissibleNodalSet R (m - 1)) (lamStar : ℝ) :
    ∃ (q_fn : ℝ → ℝ) (q : Lp ℝ p (radialMeasure n R)) (c : Fin m → ℝ),
      MemLp q_fn ∞ (radialMeasure n R) ∧
      MemLp (q : ℝ → ℝ) ∞ (radialMeasure n R) ∧
      (q : ℝ → ℝ) =ᵐ[radialMeasure n R] q_fn ∧
      (let tauExt : Fin (m + 1) → ℝ := fun i ↦
        if _ : i.1 = 0 then 0 else if _ : i.1 = m then R else tau ⟨i.1 - 1, by omega⟩
       ∀ k : Fin m, ∀ r ∈ Ioo (tauExt k.castSucc) (tauExt k.succ), q_fn r = c k) ∧
      radialEigval hn hR hp hpn q m = lamStar ∧
      q ∈ fullNodalLevelSet hn hR hp hpn m tau := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let tauExt := nodalPartitionExt R tau
  have htau0 : tauExt 0 = 0 := nodalPartitionExt_zero R tau
  have htauR : tauExt (Fin.last m) = R := nodalPartitionExt_last R (by omega) tau
  have hmono : StrictMono tauExt := strictMono_nodalPartitionExt hR htau
  have hb : 0 < tauExt ⟨1, by omega⟩ := nodalPartitionExt_one_pos (by omega) hR htau
  have hbR : tauExt ⟨1, by omega⟩ ≤ R := nodalPartitionExt_le_R (by omega) hR htau ⟨1, by omega⟩
  have ha : ∀ k : Fin (m - 1), 0 < tauExt ⟨k.1 + 1, by omega⟩ := fun k ↦
    nodalPartitionExt_pos (by omega) hR htau k
  have hab : ∀ k : Fin (m - 1),
      tauExt ⟨k.1 + 1, by omega⟩ < tauExt ⟨k.1 + 2, by omega⟩ := fun k ↦
    nodalPartitionExt_lt (by omega) hR htau k
  have hkR : ∀ k : Fin (m - 1), tauExt ⟨k.1 + 2, by omega⟩ ≤ R := fun k ↦
    nodalPartitionExt_le_R (by omega) hR htau ⟨k.1 + 2, by omega⟩
  let c₀ : ℝ :=
    lamStar - radialFirstEig hn hb hp hpn (0 : Lp ℝ p (radialMeasure n (tauExt ⟨1, by omega⟩)))
  let cA : Fin (m - 1) → ℝ := fun k ↦
    lamStar - annulusFirstEig (ha k) (hab k)
      (0 : Lp ℝ p (radialMeasureOn n (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)))
  let c : Fin m → ℝ := fun k ↦ if hk : k.1 = 0 then c₀ else cA ⟨k.1 - 1, by omega⟩
  let q_fn : ℝ → ℝ := fun r ↦
    (Ioo 0 (tauExt ⟨1, by omega⟩)).indicator (fun _ ↦ c₀) r +
      ∑ k : Fin (m - 1),
        (Ioo (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)).indicator (fun _ ↦ cA k) r
  let qL : Lp ℝ p (radialMeasure n (tauExt ⟨1, by omega⟩)) :=
    Lp.const p (radialMeasure n (tauExt ⟨1, by omega⟩)) c₀
  let qA : ∀ k : Fin (m - 1), Lp ℝ p (radialMeasureOn n
      (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)) := fun k ↦
    Lp.const p (radialMeasureOn n (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩))
      (cA k)
  let q : Lp ℝ p (radialMeasure n R) := piecewisePot (by omega) hR htau qL qA
  have hq_ae : (q : ℝ → ℝ) =ᵐ[radialMeasure n R] q_fn := by
    have hL_ae := indicator_const_ae_on_ball hbR c₀ qL (Lp.coeFn_const p _ c₀)
    have hA_ae : ∀ k : Fin (m - 1),
        (Ioo (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)).indicator (qA k : ℝ → ℝ)
          =ᵐ[radialMeasure n R]
        (Ioo (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)).indicator
          (fun _ ↦ cA k) := fun k ↦
      indicator_const_ae_on_annulus (ha k).le (hkR k) (cA k) (qA k) (Lp.coeFn_const p _ (cA k))
    have hpiece : q = ballExtendByZeroLp hbR qL +
        ∑ k : Fin (m - 1), annulusExtendByZeroLp (ha k).le (hkR k) (qA k) :=
      piecewisePot_def (by omega) hR htau qL qA
    rw [hpiece]
    filter_upwards [Lp.coeFn_add (ballExtendByZeroLp hbR qL)
        (∑ k : Fin (m - 1), annulusExtendByZeroLp (ha k).le (hkR k) (qA k)),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin (m - 1) ↦ annulusExtendByZeroLp (ha k).le (hkR k) (qA k)),
      ballExtendByZeroLp_ae hbR qL, hL_ae,
      ae_all_iff.mpr fun k : Fin (m - 1) ↦ annulusExtendByZeroLp_ae (ha k).le (hkR k) (qA k),
      ae_all_iff.mpr hA_ae] with r hadd hsum hBL hL hAA hA
    rw [hadd, Pi.add_apply, hsum, hBL, hL]
    dsimp only [q_fn]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hAA k, hA k]
  have hqfn_meas : Measurable q_fn := by
    refine (Measurable.indicator measurable_const measurableSet_Ioo).add ?_
    exact Finset.measurable_sum _ fun k _ ↦
      Measurable.indicator measurable_const measurableSet_Ioo
  have hqfn_bound : ∀ r : ℝ, ‖q_fn r‖ ≤ |c₀| + ∑ k : Fin (m - 1), |cA k| := fun r ↦ by
    dsimp only [q_fn]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hr : r ∈ Ioo 0 (tauExt ⟨1, by omega⟩) <;> simp [hr, Real.norm_eq_abs]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      by_cases hr : r ∈ Ioo (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩) <;>
        simp [hr, Real.norm_eq_abs]
  have hqfn_memLp : MemLp q_fn ∞ (radialMeasure n R) :=
    memLp_top_of_bound hqfn_meas.aestronglyMeasurable (|c₀| + ∑ k : Fin (m - 1), |cA k|)
      (ae_of_all _ hqfn_bound)
  have hq_memLp : MemLp (q : ℝ → ℝ) ∞ (radialMeasure n R) := hqfn_memLp.ae_eq hq_ae.symm
  have hq_piecewise : ∀ k : Fin m, ∀ r ∈ Ioo (tauExt k.castSucc) (tauExt k.succ),
      q_fn r = c k := by
    intro k r hr
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hc_eq : c k = c₀ := by dsimp [c]; split_ifs; rfl
      have hcast : k.castSucc = 0 := Fin.ext hk0
      have hsucc : k.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hk0])
      rw [hcast, hsucc, htau0] at hr
      have hsum0 : ∑ i : Fin (m - 1),
          (Ioo (tauExt ⟨i.1 + 1, by omega⟩) (tauExt ⟨i.1 + 2, by omega⟩)).indicator
            (fun _ ↦ cA i) r = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hri ↦ ?_) _
        have hle : tauExt ⟨1, by omega⟩ ≤ tauExt ⟨i.1 + 1, by omega⟩ :=
          hmono.monotone (Fin.le_def.mpr (by change 1 ≤ i.1 + 1; omega))
        linarith [hr.2, hri.1]
      dsimp only [q_fn]
      rw [indicator_of_mem hr, hsum0, add_zero, hc_eq]
    · let j : Fin (m - 1) := ⟨k.1 - 1, by omega⟩
      have hc_eq : c k = cA j := by
        dsimp [c]; split_ifs <;> first | rfl | omega
      have hcast : k.castSucc = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hsucc : k.succ = ⟨j.1 + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hcast, hsucc] at hr
      have hball0 : (Ioo 0 (tauExt ⟨1, by omega⟩)).indicator (fun _ ↦ c₀) r = 0 := by
        refine indicator_of_notMem (fun hr0 ↦ ?_) _
        have hle : tauExt ⟨1, by omega⟩ ≤ tauExt ⟨j.1 + 1, by omega⟩ :=
          hmono.monotone (Fin.le_def.mpr (by change 1 ≤ j.1 + 1; omega))
        linarith [hr.1, hr0.2]
      have hsum_eq : ∑ i : Fin (m - 1),
          (Ioo (tauExt ⟨i.1 + 1, by omega⟩) (tauExt ⟨i.1 + 2, by omega⟩)).indicator
            (fun _ ↦ cA i) r = cA j := by
        rw [Finset.sum_eq_single j]
        · exact indicator_of_mem hr _
        · intro i _ hij
          refine indicator_of_notMem (fun hri ↦ ?_) _
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have hle : tauExt ⟨i.1 + 2, by omega⟩ ≤ tauExt ⟨j.1 + 1, by omega⟩ :=
              hmono.monotone (Fin.le_def.mpr (by change i.1 + 2 ≤ j.1 + 1; omega))
            linarith [hr.1, hri.2]
          · have hle : tauExt ⟨j.1 + 2, by omega⟩ ≤ tauExt ⟨i.1 + 1, by omega⟩ :=
              hmono.monotone (Fin.le_def.mpr (by change j.1 + 2 ≤ i.1 + 1; omega))
            linarith [hr.2, hri.1]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      dsimp only [q_fn]
      rw [hball0, hsum_eq, zero_add, hc_eq]
  have hL_eq : radialFirstEig hn hb hp hpn (radialRestrictMeasure hbR q) = lamStar := by
    have hres : radialRestrictMeasure hbR q = 0 + qL := by
      dsimp only [q]; rw [radialRestrictMeasure_piecewisePot, zero_add]
    have hadd := radialFirstEig_add_const hn hb hp hpn
      (0 : Lp ℝ p (radialMeasure n (tauExt ⟨1, by omega⟩))) c₀
    rw [hres]
    exact hadd.trans (add_sub_cancel _ _)
  have hA_eq : ∀ k : Fin (m - 1),
      annulusFirstEig (ha k) (hab k) (radialRestrictLp (ha k).le (hkR k) q) = lamStar := by
    intro k
    have hres : radialRestrictLp (ha k).le (hkR k) q = 0 + qA k := by
      dsimp only [q]; rw [radialRestrictLp_piecewisePot, zero_add]
    have hadd := annulusFirstEig_add_const (n := n) (ha k) (hab k)
      (0 : Lp ℝ p (radialMeasureOn n (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)))
      (cA k)
    rw [hres]
    exact hadd.trans (add_sub_cancel _ _)
  let φ₀ := ballGroundState hn hb hp hpn (radialRestrictMeasure hbR q)
  let φ : ∀ k : Fin (m - 1),
      AnnulusH10 (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩) := fun k ↦
    annulusGroundState (ha k) (hab k) (radialRestrictLp (ha k).le (hkR k) q)
  have hφ₀_eig : IsWeakRadialEigenSol hn hb hp hpn (radialRestrictMeasure hbR q) lamStar φ₀ := by
    rw [isWeakRadialEigenSol_iff]; intro v; rw [← hL_eq]
    exact radialForm_ballGroundState hn hb hp hpn (radialRestrictMeasure hbR q) v
  have hφ_eig : ∀ (k : Fin (m - 1))
      (v : AnnulusH10 (tauExt ⟨k.1 + 1, by omega⟩) (tauExt ⟨k.1 + 2, by omega⟩)),
      annulusForm (ha k) (hab k) (radialRestrictLp (ha k).le (hkR k) q) (φ k) v =
        lamStar * ⟪annulusValL n _ _ (ha k) (hab k) (φ k),
          annulusValL n _ _ (ha k) (hab k) v⟫_ℝ := fun k v ↦ by
    rw [← hA_eq k]; exact annulusForm_annulusGroundState (ha k) (hab k) _ v
  have hd₀ : radialEigDerivRep n (tauExt ⟨1, by omega⟩) (by omega) φ₀
      (tauExt ⟨1, by omega⟩) < 0 := by
    rw [radialEigDerivRep_apply, radialInhomDerivRep_def, ← ballEigDerivRep_def]
    exact ballGroundState_deriv_right_neg hn hb hp hpn _
  have hd_left : ∀ k : Fin (m - 1), 0 < fluxGlueRightDeriv hmono φ k := fun k ↦ by
    rw [fluxGlueRightDeriv_def]; exact annulusGroundState_deriv_left_pos (ha k) (hab k) _
  have hE_eig := isWeakRadialEigenSol_fluxGluedEigenfun hn (by omega) hR hp hpn q htau0 htauR
    hmono hφ₀_eig hφ_eig fun k ↦ (hd_left k).ne'
  have hE_ne := fluxGluedEigenfun_ne_zero (by omega) (by omega) htau0 htauR hmono (φ₀ := φ₀) φ
    (ballGroundState_ne_zero hn hb hp hpn _)
  have hE_zeros : ∀ r ∈ Ioo 0 R,
      radialRep n R (by omega) (fluxGluedEigenfun (by omega) (by omega) htau0 htauR hmono φ₀ φ)
          r = 0 ↔
        ∃ j : Fin (m - 1), r = tau j := fun r hr ↦ by
    rw [radialRep_fluxGluedEigenfun_eq_zero_iff (by omega) (by omega) htau0 htauR hmono
      (fun _ h ↦ ballGroundState_pos hn hb hp hpn _ h)
      (fun _ _ h ↦ annulusGroundState_pos _ _ _ h) hd₀ hd_left
      (fun _ ↦ annulusGroundState_deriv_right_neg _ _ _) hr]
    exact exists_congr fun j ↦ by dsimp only [tauExt]; rw [nodalPartitionExt_succ]
  obtain ⟨hlam, _, hnodal⟩ :=
    nodalVec_eq_of_isWeakRadialEigenSol hn hR hp hpn hm hE_ne hE_eig htau hE_zeros
  refine ⟨q_fn, q, c, hqfn_memLp, hq_memLp, hq_ae, ?_, hlam.symm, ?_⟩
  · have htauExt_eq : (fun i : Fin (m + 1) ↦
        if _ : i.1 = 0 then 0 else if _ : i.1 = m then R else tau ⟨i.1 - 1, by omega⟩) =
        tauExt := by
      ext i; exact (nodalPartitionExt_def R tau i).symm
    rw [htauExt_eq]
    exact hq_piecewise
  · rw [mem_fullNodalLevelSet_iff]; exact hnodal

/-- **Admissibility realization**: for every `m ≥ 2` and
`tau ∈ admissibleNodalSet R (m - 1)`, there exists an `L^\infty`-bounded piecewise constant
radial potential `q_τ ∈ S^{(m)}_\tau`, and hence `S^{(m)}_\tau` is nonempty. -/
theorem thm_nonempty_full {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hm : 2 ≤ m) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {tau : Fin (m - 1) → ℝ}
    (htau : tau ∈ admissibleNodalSet R (m - 1)) :
    (∃ (q_fn : ℝ → ℝ) (q : Lp ℝ p (radialMeasure n R)) (c : Fin m → ℝ),
      MemLp q_fn ∞ (radialMeasure n R) ∧
      MemLp (q : ℝ → ℝ) ∞ (radialMeasure n R) ∧
      (q : ℝ → ℝ) =ᵐ[radialMeasure n R] q_fn ∧
      (let tauExt : Fin (m + 1) → ℝ := fun i ↦
        if _ : i.1 = 0 then 0 else if _ : i.1 = m then R else tau ⟨i.1 - 1, by omega⟩
       ∀ k : Fin m, ∀ r ∈ Ioo (tauExt k.castSucc) (tauExt k.succ), q_fn r = c k) ∧
      q ∈ fullNodalLevelSet hn hR hp hpn m tau) ∧
    (fullNodalLevelSet hn hR hp hpn m tau).Nonempty := by
  obtain ⟨q_fn, q, c, hqfn_mem, hq_mem, hq_ae, hq_pw, _, hmem⟩ :=
    exists_piecewiseConst_mem_fullNodalLevelSet hn hm hR hp hpn htau 0
  exact ⟨⟨q_fn, q, c, hqfn_mem, hq_mem, hq_ae, hq_pw, hmem⟩, ⟨q, hmem⟩⟩

/-- Nonemptiness of the full nodal constraint set `S^{(m)}_\tau` for every
`tau ∈ admissibleNodalSet R (m - 1)`. -/
theorem nonempty_fullNodalLevelSet {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {tau : Fin (m - 1) → ℝ}
    (htau : tau ∈ admissibleNodalSet R (m - 1)) :
    (fullNodalLevelSet hn hR hp hpn m tau).Nonempty :=
  (thm_nonempty_full hn hm hR hp hpn htau).2

/-- **Single-node realization**: for every `m ≥ 2`,
`j : Fin (m - 1)`, and `Tstar ∈ Ioo 0 R`, the single-node constraint set `S_{j,m}(T^*)` is
nonempty (realized by a bounded piecewise constant potential). -/
theorem thm_nonempty_single {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hm : 2 ≤ m) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (j : Fin (m - 1)) {Tstar : ℝ}
    (hT : Tstar ∈ Ioo 0 R) :
    (singleNodalLevelSet hn hR hp hpn m j Tstar).Nonempty := by
  let tau : Fin (m - 1) → ℝ := fun i ↦
    if (i.1 : ℕ) ≤ j.1 then
      ((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) * Tstar
    else
      Tstar + ((i.1 - j.1 : ℕ) : ℝ) / ((m - 1 - j.1 : ℕ) : ℝ) * (R - Tstar)
  have htau_j : tau j = Tstar := by
    dsimp [tau]
    split_ifs with h
    · rw [div_self (by positivity), one_mul]
    · exact absurd le_rfl h
  have htau_mono : StrictMono tau := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    have hj1 : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
    have hrem : (0 : ℝ) < ((m - 1 - j.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt j.isLt
    dsimp [tau]
    split_ifs with ha hb
    · refine mul_lt_mul_of_pos_right ?_ hT.1
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hab') hj1
    · have hle : ((a.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) * Tstar ≤ Tstar :=
        mul_le_of_le_one_left hT.1.le
          ((div_le_one hj1).mpr (by exact_mod_cast Nat.succ_le_succ ha))
      have hpos : 0 < ((b.1 - j.1 : ℕ) : ℝ) / ((m - 1 - j.1 : ℕ) : ℝ) * (R - Tstar) := by
        have hbgt : 0 < b.1 - j.1 := by omega
        exact mul_pos (div_pos (by exact_mod_cast hbgt) hrem) (sub_pos.mpr hT.2)
      linarith
    · omega
    · refine add_lt_add_right (mul_lt_mul_of_pos_right ?_ (sub_pos.mpr hT.2)) Tstar
      exact div_lt_div_of_pos_right (by exact_mod_cast show a.1 - j.1 < b.1 - j.1 by omega) hrem
  have htau_mem : ∀ i : Fin (m - 1), tau i ∈ Ioo 0 R := fun i ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · refine ⟨?_, (htau_mono hij).trans_eq htau_j |>.trans hT.2⟩
      dsimp [tau]
      split_ifs with h
      · exact mul_pos (div_pos (by positivity) (by positivity)) hT.1
      · exact absurd (Fin.val_le_of_le hij.le) h
    · rwa [htau_j]
    · refine ⟨hT.1.trans (htau_j ▸ htau_mono hij), ?_⟩
      dsimp [tau]
      split_ifs with h
      · exact absurd h (not_le_of_gt (Fin.lt_def.mp hij))
      · have hlt : ((i.1 - j.1 : ℕ) : ℝ) / ((m - 1 - j.1 : ℕ) : ℝ) < 1 := by
          have hi : i.1 < m - 1 := i.isLt
          have hrem : (0 : ℝ) < ((m - 1 - j.1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_pos_of_lt j.isLt
          exact (div_lt_one hrem).mpr (by exact_mod_cast show i.1 - j.1 < m - 1 - j.1 by omega)
        linarith [mul_lt_of_lt_one_left (sub_pos.mpr hT.2) hlt]
  obtain ⟨q, hq⟩ := nonempty_fullNodalLevelSet hn hm hR hp hpn
    (mem_admissibleNodalSet_iff.mpr ⟨htau_mono, htau_mem⟩)
  refine ⟨q, ?_⟩
  rw [mem_singleNodalLevelSet_iff, nodalRadius_apply,
    (mem_fullNodalLevelSet_iff hn hR hp hpn).mp hq, htau_j]

end Realization

/-! ### 3. Linear Independence of Nodal Differentials -/

section LinearIndependence

/-- **Linear independence of nodal Fréchet derivatives**: for any `m`
and `q ∈ L^p_w(0, R)`, the continuous linear functionals
`j ↦ D_q T_{j,m}(q)` (`j : Fin (m - 1)`) are linearly independent over `ℝ`. -/
theorem linearIndependent_fderiv_nodalRadius {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin (m - 1) ↦ fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q) := by
  let E := radialEigFun hn hR hp hpn q m
  let T : Fin (m - 1) → ℝ := fun j ↦ nodalRadius hn hR hp hpn q m j
  let denom : Fin (m - 1) → ℝ := fun j ↦
    radialWeight n (T j) * radialEigDerivRep n R (by omega) E (T j) ^ 2
  let a : Fin (m - 1) → ℝ := fun j ↦ nodalRightMass hn hR hp hpn q m j / denom j
  let b : Fin (m - 1) → ℝ := fun j ↦ -(nodalLeftMass hn hR hp hpn q m j / denom j)
  have hT_mono : StrictMono T := fun i j hij ↦ by
    dsimp [T]; rw [nodalRadius_apply, nodalRadius_apply]
    exact strictMono_nodalVec hn hR hp hpn q m hij
  have hT_mem : ∀ j : Fin (m - 1), T j ∈ Ioo 0 R := fun j ↦ nodalRadius_mem_Ioo hn hR hp hpn q m j
  have hdenom_pos : ∀ j : Fin (m - 1), 0 < denom j := fun j ↦ by
    have hm : 1 ≤ m := by have := j.isLt; omega
    have hE0 := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm (hT_mem j)).mpr ⟨j, rfl⟩
    have hd_ne := radialEigDerivRep_ne_zero_of_eq_zero
      (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
      (radialEigFun_ne_zero hn hR hp hpn q m) (Ioo_subset_Ioc_self (hT_mem j)) hE0
    exact mul_pos (radialWeight_pos (hT_mem j).1) (sq_pos_of_ne_zero hd_ne)
  have hab : ∀ j : Fin (m - 1), a j ≠ b j := fun j heq ↦ by
    have hsub : a j - b j = (denom j)⁻¹ := by
      dsimp [a, b]
      rw [sub_neg_eq_add, ← add_div, add_comm (nodalRightMass _ _ _ _ _ _ _),
        nodalLeftMass_add_nodalRightMass hn hR hp hpn q m j, one_div]
    rw [heq, sub_self] at hsub
    exact (inv_pos.mpr (hdenom_pos j)).ne' hsub.symm
  have hZ_fin : {r ∈ Ioo 0 R | radialRep n R (by omega) E r = 0}.Finite :=
    finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
      (radialEigFun_ne_zero hn hR hp hpn q m) (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  have hW_ne : ∀ᵐ r ∂(radialMeasure n R), radialRep n R (by omega) E r ^ 2 ≠ 0 := by
    rw [ae_radialMeasure_iff]
    have hZ_ae : ∀ᵐ r : ℝ ∂volume, r ∉ {r ∈ Ioo 0 R | radialRep n R (by omega) E r = 0} :=
      ae_iff.mpr (by simpa [and_assoc] using hZ_fin.measure_zero volume)
    filter_upwards [hZ_ae] with r hr hrI
    exact pow_ne_zero 2 fun hz ↦ hr ⟨hrI, hz⟩
  refine linearIndependent_dual_of_stepJump_mul
    (fun j ↦ fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q)
    hT_mono hT_mem
    (fun j _ hr ↦ nodalKernel_eq_left hn hR hp hpn q m j hr.2)
    (fun j _ hr ↦ nodalKernel_eq_right hn hR hp hpn q m j hr.1.le)
    hab hW_ne
    (fun j ↦ memLp_nodalGrad hn hR hp hpn q m j)
    (fun j h ↦ fderiv_nodalRadius_apply hn hR hp hpn q m j h)

/-- Projection identity `(proj j) ∘ D_q T_m(q) = D_q T_{j,m}(q)`. -/
theorem proj_comp_fderiv_nodalVec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1)) :
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m - 1) ↦ ℝ) j).comp
        (fderiv ℝ (fun q' ↦ nodalVec hn hR hp hpn q' m) q) =
      fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q := by
  have hcomp : (fun q' ↦ nodalRadius hn hR hp hpn q' m j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m - 1) ↦ ℝ) j) ∘
        (fun q' ↦ nodalVec hn hR hp hpn q' m) := by
    ext q'; simp
  have hd : HasFDerivAt (fun q' ↦ nodalVec hn hR hp hpn q' m)
      (fderiv ℝ (fun q' ↦ nodalVec hn hR hp hpn q' m) q) q :=
    ((contDiffAt_nodalVec hn hR hp hpn m q).differentiableAt one_ne_zero).hasFDerivAt
  rw [hcomp]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m - 1) ↦ ℝ) j).hasFDerivAt.comp q
    hd).fderiv.symm

/-- Surjectivity of `D_q T_m(q) : L^p_w(0, R) →L[ℝ] (Fin (m - 1) → ℝ)` at every potential `q`. -/
theorem surjective_fderiv_nodalVec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    Function.Surjective (fderiv ℝ (fun q' ↦ nodalVec hn hR hp hpn q' m) q) := by
  rw [surjective_pi_clm_iff_linearIndependent]
  simpa only [proj_comp_fderiv_nodalVec hn hR hp hpn q m] using
    linearIndependent_fderiv_nodalRadius hn hR hp hpn q m

/-- Every individual nodal radius differential `D_q T_{j,m}(q)` is nonzero. -/
theorem fderiv_nodalRadius_ne_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1)) :
    fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q ≠ 0 :=
  (linearIndependent_fderiv_nodalRadius hn hR hp hpn q m).ne_zero j

end LinearIndependence

/-! ### 4. Banach Submanifold Structure -/

section ManifoldStructure

/-- **Full nodal level-set submanifold theorem**: for every `m ≥ 2`,
`tau ∈ admissibleNodalSet R (m - 1)`, and `q₀ ∈ S^{(m)}_\tau`, `S^{(m)}_\tau` is a `C¹`
embedded Banach submanifold of `L^p_w(0, R)` of codimension `m - 1`. -/
theorem exists_isManifold_fullNodalLevelSet {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {m : ℕ} (_hm : 2 ≤ m) {tau : Fin (m - 1) → ℝ} (_htau : tau ∈ admissibleNodalSet R (m - 1))
    {q₀ : Lp ℝ p (radialMeasure n R)} (hq₀ : q₀ ∈ fullNodalLevelSet hn hR hp hpn m tau) :
    Module.finrank ℝ
        (Lp ℝ p (radialMeasure n R) ⧸
          (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker) = m - 1 ∧
    ∃ C : ChartedSpace (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker
        (fullNodalLevelSet hn hR hp hpn m tau),
      let := C
      IsManifold 𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker) 1
        (fullNodalLevelSet hn hR hp hpn m tau) ∧
      Manifold.IsSmoothEmbedding
        𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker)
        𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
        (Subtype.val : fullNodalLevelSet hn hR hp hpn m tau → Lp ℝ p (radialMeasure n R)) := by
  have hcodim : Module.finrank ℝ
      (Lp ℝ p (radialMeasure n R) ⧸
        (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker) = m - 1 := by
    rw [finrank_quotient_ker_eq _ (surjective_fderiv_nodalVec hn hR hp hpn q₀ m),
      Module.finrank_fin_fun]
  have hset : fullNodalLevelSet hn hR hp hpn m tau =
      (fun q ↦ nodalVec hn hR hp hpn q m) ⁻¹' {tau} := by
    ext q; simp
  refine ⟨hcodim, ?_⟩
  rw [hset]
  exact exists_isManifold_preimage_regularValue (by simpa [hset] using hq₀)
    fun q _ ↦ ⟨contDiffAt_nodalVec hn hR hp hpn m q, surjective_fderiv_nodalVec hn hR hp hpn q m⟩

/-- **Single-node hypersurface theorem**: for every `2 ≤ m`,
`j : Fin (m - 1)`, `Tstar ∈ Ioo 0 R`, and `q₀ ∈ S_{j,m}(T^*)`, `S_{j,m}(T^*)` is a codimension-`1`
`C¹` embedded Banach hypersurface of `L^p_w(0, R)`. -/
theorem exists_isManifold_singleNodalLevelSet {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {m : ℕ} (_hm : 2 ≤ m) (j : Fin (m - 1)) {Tstar : ℝ} (_hT : Tstar ∈ Ioo 0 R)
    {q₀ : Lp ℝ p (radialMeasure n R)}
    (hq₀ : q₀ ∈ singleNodalLevelSet hn hR hp hpn m j Tstar) :
    Module.finrank ℝ
        (Lp ℝ p (radialMeasure n R) ⧸
          (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker) = 1 ∧
    ∃ C : ChartedSpace (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker
        (singleNodalLevelSet hn hR hp hpn m j Tstar),
      let := C
      IsManifold 𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker) 1
        (singleNodalLevelSet hn hR hp hpn m j Tstar) ∧
      Manifold.IsSmoothEmbedding
        𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker)
        𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
        (Subtype.val : singleNodalLevelSet hn hR hp hpn m j Tstar →
          Lp ℝ p (radialMeasure n R)) := by
  have hset : singleNodalLevelSet hn hR hp hpn m j Tstar =
      (fun q ↦ nodalRadius hn hR hp hpn q m j) ⁻¹' {Tstar} := by
    ext q; simp
  rw [hset]
  exact exists_isManifold_preimage_regularValue_real (by simpa [hset] using hq₀)
    fun q _ ↦ ⟨contDiffAt_nodalRadius hn hR hp hpn m q j,
      fderiv_nodalRadius_ne_zero hn hR hp hpn q m j⟩

end ManifoldStructure

/-! ### 5. Global and Local Non-Uniqueness -/

section Nonuniqueness

/-- Constant-shift invariance of the finite nodal map `T_I(q + a) = T_I(q)`. -/
theorem finiteNodalMap_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (q : Lp ℝ p (radialMeasure n R)) (a : ℝ) :
    finiteNodalMap hn hR hp hpn I (q + Lp.const p (radialMeasure n R) a) =
      finiteNodalMap hn hR hp hpn I q := by
  ext l; simp only [finiteNodalMap_apply, nodalRadius_add_const]

/-- Constant-shift invariance of finite nodal level sets:
`q ∈ S_I(\tau) → q + a ∈ S_I(\tau)` for every `a : ℝ`. -/
theorem mem_finiteNodalLevelSet_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) {tau : Fin N → ℝ} {q : Lp ℝ p (radialMeasure n R)}
    (hq : q ∈ finiteNodalLevelSet hn hR hp hpn I tau) (a : ℝ) :
    q + Lp.const p (radialMeasure n R) a ∈ finiteNodalLevelSet hn hR hp hpn I tau := by
  rw [mem_finiteNodalLevelSet_iff, finiteNodalMap_add_const]
  exact (mem_finiteNodalLevelSet_iff hn hR hp hpn).mp hq

/-- **Global non-uniqueness**: constant potential shifts
leave every finite nodal map `T_I` and finite nodal level set `S_I(\tau)` invariant. -/
theorem thm_global_nonunique {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1))
    {tau : Fin N → ℝ} (q : Lp ℝ p (radialMeasure n R)) (a : ℝ) :
    finiteNodalMap hn hR hp hpn I (q + Lp.const p (radialMeasure n R) a) =
        finiteNodalMap hn hR hp hpn I q ∧
      (q ∈ finiteNodalLevelSet hn hR hp hpn I tau →
        q + Lp.const p (radialMeasure n R) a ∈ finiteNodalLevelSet hn hR hp hpn I tau) :=
  ⟨finiteNodalMap_add_const hn hR hp hpn I q a,
    fun hq ↦ mem_finiteNodalLevelSet_add_const hn hR hp hpn I hq a⟩

/-- The constant potential `1` lies in `ker D_q T_I(q)` for every finite index family `I`. -/
theorem const_mem_ker_fderiv_finiteNodalMap {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) (q : Lp ℝ p (radialMeasure n R)) :
    Lp.const p (radialMeasure n R) 1 ∈ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q).ker := by
  rw [LinearMap.mem_ker]
  ext l
  change fderiv ℝ (finiteNodalMap hn hR hp hpn I) q (Lp.const p (radialMeasure n R) 1) l = 0
  rw [fderiv_finiteNodalMap_apply]
  exact (cor_translation_diff hn hR hp hpn q (I l).1 (I l).2).2

/-- **Local non-uniqueness at a regular point**: if
`q₀ ∈ S_I(\tau)` is regular for `T_I`, then near `q₀` the level set `S_I(\tau)` is a `C¹`
embedded Banach submanifold of codimension `N` with infinite-dimensional tangent space
`ker DT_I(q₀)`, every neighborhood of `q₀` contains infinitely many elements of `S_I(\tau)`,
and `ker DT_I(q₀)` contains nonconstant first-order perturbation directions. -/
theorem thm_local_nonunique {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {N : ℕ}
    (I : Fin N → Σ m : ℕ, Fin (m - 1)) {tau : Fin N → ℝ} {q₀ : Lp ℝ p (radialMeasure n R)}
    (hq₀ : q₀ ∈ finiteNodalLevelSet hn hR hp hpn I tau)
    (hreg : IsRegularNodalPoint hn hR hp hpn I q₀) :
    Module.finrank ℝ
        (Lp ℝ p (radialMeasure n R) ⧸ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker) = N ∧
    ¬ FiniteDimensional ℝ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker ∧
    (∃ U : Set (Lp ℝ p (radialMeasure n R)), IsOpen U ∧ q₀ ∈ U ∧
      ∃ C : ChartedSpace (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker
          (U ∩ finiteNodalLevelSet hn hR hp hpn I tau : Set (Lp ℝ p (radialMeasure n R))),
        let := C
        IsManifold 𝓘(ℝ, (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker) 1
          (U ∩ finiteNodalLevelSet hn hR hp hpn I tau : Set (Lp ℝ p (radialMeasure n R))) ∧
        Manifold.IsSmoothEmbedding
          𝓘(ℝ, (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker)
          𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
          (Subtype.val : (U ∩ finiteNodalLevelSet hn hR hp hpn I tau :
            Set (Lp ℝ p (radialMeasure n R))) → Lp ℝ p (radialMeasure n R))) ∧
    (∀ U ∈ 𝓝 q₀, (U ∩ finiteNodalLevelSet hn hR hp hpn I tau).Infinite) ∧
    (∃ v ∈ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker,
      v ∉ Submodule.span ℝ {Lp.const p (radialMeasure n R) (1 : ℝ)}) := by
  have hsurj : Function.Surjective (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀) :=
    (isRegularNodalPoint_iff hn hR hp hpn I q₀).mp hreg
  have hcd := contDiffAt_finiteNodalMap hn hR hp hpn I q₀
  have hval : finiteNodalMap hn hR hp hpn I q₀ = tau :=
    (mem_finiteNodalLevelSet_iff hn hR hp hpn).mp hq₀
  have hset : finiteNodalLevelSet hn hR hp hpn I tau =
      (finiteNodalMap hn hR hp hpn I) ⁻¹' {tau} := by
    ext q; simp
  have hcodim : Module.finrank ℝ
      (Lp ℝ p (radialMeasure n R) ⧸ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker) = N := by
    rw [finrank_quotient_ker_eq _ hsurj, Module.finrank_fin_fun]
  have hnonuniq := local_nonunique_of_regular_infiniteDim
    (radialLp_not_finiteDimensional hR) hcd hval hsurj
  have hman := exists_isManifold_local_preimage_of_surjective hcd hval hsurj
  rw [← hset] at hman hnonuniq
  exact ⟨hcodim, hnonuniq.1, hman, hnonuniq.2.1,
    hnonuniq.2.2 (Lp.const p (radialMeasure n R) (1 : ℝ))⟩

/-- **Single-node local non-uniqueness**: for every
`2 ≤ m`, `j : Fin (m - 1)`, and `q₀ ∈ L^p_w(0, R)`, the single-node level set
`{q' : T_{j,m}(q') = T_{j,m}(q₀)}` is locally an infinite-dimensional codimension-`1` `C¹`
embedded hypersurface near `q₀`. -/
theorem cor_single_local_nonunique {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {m : ℕ} (_hm : 2 ≤ m)
    (j : Fin (m - 1)) (q₀ : Lp ℝ p (radialMeasure n R)) :
    let S := {q' : Lp ℝ p (radialMeasure n R) |
      nodalRadius hn hR hp hpn q' m j = nodalRadius hn hR hp hpn q₀ m j}
    Module.finrank ℝ
        (Lp ℝ p (radialMeasure n R) ⧸
          (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀).ker) = 1 ∧
    ¬ FiniteDimensional ℝ (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀).ker ∧
    (∃ U : Set (Lp ℝ p (radialMeasure n R)), IsOpen U ∧ q₀ ∈ U ∧
      ∃ C : ChartedSpace (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀).ker
          (U ∩ S : Set (Lp ℝ p (radialMeasure n R))),
        let := C
        IsManifold 𝓘(ℝ, (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀).ker) 1
          (U ∩ S : Set (Lp ℝ p (radialMeasure n R))) ∧
        Manifold.IsSmoothEmbedding
          𝓘(ℝ, (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀).ker)
          𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
          (Subtype.val : (U ∩ S : Set (Lp ℝ p (radialMeasure n R))) →
            Lp ℝ p (radialMeasure n R))) ∧
    (∀ U ∈ 𝓝 q₀, (U ∩ S).Infinite) ∧
    (∃ v ∈ (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀).ker,
      v ∉ Submodule.span ℝ {Lp.const p (radialMeasure n R) (1 : ℝ)}) := by
  have hcd := contDiffAt_nodalRadius hn hR hp hpn m q₀ j
  have hne := fderiv_nodalRadius_ne_zero hn hR hp hpn q₀ m j
  have hsurj : Function.Surjective (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q₀) :=
    surjective_fderiv_real_iff_ne_zero.2 hne
  have hloc := local_nonunique_real_of_fderiv_ne_zero (radialLp_not_finiteDimensional hR) hcd hne
  have hnonuniq := local_nonunique_of_regular_infiniteDim
    (radialLp_not_finiteDimensional hR) hcd rfl hsurj
  exact ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2,
    hnonuniq.2.2 (Lp.const p (radialMeasure n R) (1 : ℝ))⟩

end Nonuniqueness

end Papers.arxiv_2609_16481

end
