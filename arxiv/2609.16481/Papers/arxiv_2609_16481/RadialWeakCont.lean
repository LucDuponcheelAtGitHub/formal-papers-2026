module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2609_16481.RadialOscillation
public import Papers.arxiv_2609_16481.SubintervalWeakCont

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Continuity of Radial Eigenvalues, Eigenfunctions, and Nodes (`arXiv:2609.16481`)

Weak sequential continuity of Dirichlet eigenvalues $\lambda_m(q)$, strong $H^1_{w,R}(0, R)$,
$L^2_w(0, R)$, and $C^1([a, R])$ convergence of canonical normalized eigenfunctions $E_m(\cdot; q)$,
weak sequential continuity of ordered interior nodal radii $T_{j,m}(q)$ and $T_m(q)$, norm
continuity corollaries, and weak sequential closedness of nodal-constraint preimages under
standard Lean axioms, for Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse
nodal problems for singular weighted Sturm--Liouville equations: variational selection and spectral
matching* (`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

- **Orthogonal-complement Rayleigh bound**: `radialEigvalSeq_mul_norm_sq_le_of_ortho`.
- **Eigenvalue convergence**: `tendsto_radialEigvalSeq_of_weak`,
  `tendsto_radialEigval_of_weak`, `tendsto_radialEigvalSeq_of_tendsto_weakSpace`,
  `tendsto_radialEigval_of_tendsto_weakSpace`.
- **Strong `H¹`, `L²_w`, and `C¹([a, R])` convergence of `radialEigFun`**:
  `tendsto_radialEigFun_of_weak`, `tendsto_radialValL_radialEigFun_of_weak`,
  `tendstoUniformlyOn_radialRep_radialEigFun_of_weak`,
  `tendstoUniformlyOn_radialEigDerivRep_radialEigFun_of_weak`,
  `tendsto_radialEigFun_of_tendsto_weakSpace`,
  `tendsto_radialValL_radialEigFun_of_tendsto_weakSpace`.
- **Nodal convergence, strong continuity, and weak-closedness**:
  `tendsto_nodalRadius_of_weak`, `tendsto_nodalVec_of_weak`,
  `tendsto_nodalRadius_of_tendsto_weakSpace`, `tendsto_nodalVec_of_tendsto_weakSpace`,
  `continuous_radialEigval`, `continuous_radialEigFun`, `continuous_nodalRadius`,
  `continuous_nodalVec`, `isWeakSeqClosed_nodalVec_preimage`,
  `isWeakSeqClosed_nodalRadius_preimage`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 2 (`\label{lem:weak-continuity}`, lines 787--996) and the weak
closedness step of Section 4. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Orthogonal-Complement Rayleigh Bound and Weak Eigenfunction Limits -/

private lemma radialShiftedForm_self_nonneg_of_spec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (z : RadialH10 n R) :
    0 ≤ radialShiftedForm hn hR hp hpn q
      (radialFormBoundConst n R p (1 / 2) ‖q‖ + 1 / 2) z z := by
  obtain ⟨c, hc, hco⟩ := isCoercive_radialShiftedForm hn hR hp hpn (le_refl ‖q‖) le_rfl
  exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg z)) (norm_nonneg z)).trans (hco z)

private lemma inner_radialValL_radialEigvalEigvec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q' : Lp ℝ p (radialMeasure n R))
    (l₁ l₂ : ℕ) :
    ⟪radialValL n R (by omega) (radialEigvalEigvec hn hR hp hpn q' l₁),
      radialValL n R (by omega) (radialEigvalEigvec hn hR hp hpn q' l₂)⟫_ℝ =
      if l₁ = l₂ then 1 else 0 := by
  have hspec := radialForm_exists_spectral_sequence hn hR hp hpn (le_refl ‖q'‖)
  have hval := hspec.choose_spec.choose_spec.choose_spec.2.2.2.1
  rw [radialEigvalEigvec_def, hval l₁, hval l₂,
    (orthonormal_iff_ite.mp hspec.choose.orthonormal) l₁ l₂]

private lemma exists_subseq_weak_radialH10 {n : ℕ} {R C : ℝ} {u : ℕ → RadialH10 n R}
    (hu : ∀ i, ‖u i‖ ≤ C) :
    ∃ (w₀ : RadialH10 n R) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun i ↦ toWeakSpace ℝ (RadialH10 n R) (u (ψ i))) atTop
        (𝓝 (toWeakSpace ℝ (RadialH10 n R) w₀)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ)
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      (isBounded_closedBall (x := (0 : RadialH10 n R)) (r := C)))
    fun i ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hu i

/-- **Orthogonal-complement Rayleigh lower bound**: if `w ∈ RadialH10 n R` is `L²_w`-orthogonal
to the first `k₀` spectral eigenfunctions of `q`, then
`radialEigvalSeq q k₀ * ‖radialValL w‖^2 ≤ radialForm q w w`. -/
theorem radialEigvalSeq_mul_norm_sq_le_of_ortho {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (k₀ : ℕ) (w : RadialH10 n R)
    (hortho : ∀ l < k₀,
      ⟪radialValL n R (by omega) w,
        radialValL n R (by omega) (radialEigvalEigvec hn hR hp hpn q l)⟫_ℝ = 0) :
    radialEigvalSeq hn hR hp hpn q k₀ * ‖radialValL n R (by omega) w‖ ^ 2 ≤
      radialForm hn hR hp hpn q w w := by
  let hspec := radialForm_exists_spectral_sequence hn hR hp hpn (le_refl ‖q‖)
  let b := hspec.choose; let lam := hspec.choose_spec.choose
  let e := hspec.choose_spec.choose_spec.choose
  obtain ⟨hmono, _, _, hval, heig⟩ := hspec.choose_spec.choose_spec.choose_spec
  let μ : ℝ := radialFormBoundConst n R p (1 / 2) ‖q‖ + 1 / 2
  let B := radialShiftedForm hn hR hp hpn q μ
  let J := radialValL n R (by omega)
  have hBe : ∀ k v, B (e k) v = (lam k + μ) * ⟪b k, J v⟫_ℝ := fun k v ↦ by
    dsimp [B]; rw [radialShiftedForm_apply, heig k v, hval k]; ring
  have hbound : ∀ N : ℕ, ∑ l ∈ Finset.range N, (lam l + μ) * (b.repr (J w) l) ^ 2 ≤ B w w := by
    intro N
    let c : ℕ → ℝ := fun l ↦ b.repr (J w) l
    let s : RadialH10 n R := ∑ l ∈ Finset.range N, c l • e l
    have hnn := radialShiftedForm_self_nonneg_of_spec hn hR hp hpn q (w - s)
    have hBsw : B s w = ∑ l ∈ Finset.range N, (lam l + μ) * (c l) ^ 2 := by
      simp only [s, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hBe]
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [c]; rw [b.repr_apply_apply]; ring
    have hBws : B w s = ∑ l ∈ Finset.range N, (lam l + μ) * (c l) ^ 2 := by
      rw [radialShiftedForm_symm]; exact hBsw
    have hJs : J s = ∑ m ∈ Finset.range N, c m • b m := by
      dsimp only [s, J]; rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul]; exact congrArg (c m • ·) (hval m)
    have hBss : B s s = ∑ l ∈ Finset.range N, (lam l + μ) * (c l) ^ 2 := by
      have hinner : ∀ l ∈ Finset.range N, B (e l) s = (lam l + μ) * c l := fun l hl ↦ by
        rw [hBe, hJs, inner_sum]
        have hterm : ∀ m ∈ Finset.range N, ⟪b l, c m • b m⟫_ℝ = if l = m then c l else 0 :=
          fun m _ ↦ by
            rw [real_inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) l m]
            split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      calc B s s = ∑ l ∈ Finset.range N, c l * B (e l) s := by
            conv_lhs => arg 1; dsimp only [s]
            simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
        _ = ∑ l ∈ Finset.range N, (lam l + μ) * (c l) ^ 2 :=
            Finset.sum_congr rfl fun l hl ↦ by rw [hinner l hl]; ring
    simp only [map_sub, sub_apply] at hnn; linarith
  have hcl_zero : ∀ l < k₀, b.repr (J w) l = 0 := fun l hl ↦ by
    rw [b.repr_apply_apply, real_inner_comm, ← hval l]
    simpa only [J, radialEigvalEigvec_def] using hortho l hl
  have hterm_le : ∀ l : ℕ, (lam k₀ + μ) * (b.repr (J w) l) ^ 2 ≤
      (lam l + μ) * (b.repr (J w) l) ^ 2 := fun l ↦ by
    rcases lt_or_ge l k₀ with hl | hl
    · simp [hcl_zero l hl]
    · exact mul_le_mul_of_nonneg_right (by linarith [hmono hl]) (sq_nonneg _)
  have hsum_le : ∀ N : ℕ,
      (lam k₀ + μ) * ∑ l ∈ Finset.range N, (b.repr (J w) l) ^ 2 ≤ B w w := fun N ↦ by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun l _ ↦ hterm_le l).trans (hbound N)
  have hparseval : HasSum (fun l ↦ (b.repr (J w) l) ^ 2) (‖J w‖ ^ 2) := by
    simpa only [b.repr_apply_apply, real_inner_self_eq_norm_sq, sq] using
      (b.hasSum_inner_mul_inner (J w) (J w)).congr_fun fun l ↦ by rw [real_inner_comm (J w) (b l)]
  have hres := le_of_tendsto (tendsto_const_nhds.mul hparseval.tendsto_sum_nat)
    (Eventually.of_forall hsum_le)
  rw [show B w w = radialForm hn hR hp hpn q w w + μ * ‖J w‖ ^ 2 by
    dsimp [B]; rw [radialShiftedForm_apply, real_inner_self_eq_norm_sq]] at hres
  rw [radialEigvalSeq_def]
  change lam k₀ * ‖J w‖ ^ 2 ≤ radialForm hn hR hp hpn q w w; linarith

private lemma radialPotentialForm_symm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q' : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    radialPotentialForm hn hR hp hpn q' u v = radialPotentialForm hn hR hp hpn q' v u := by
  simp only [radialPotentialForm_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma radialPotentialForm_polar {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q' : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    4 * radialPotentialForm hn hR hp hpn q' u v =
      radialPotentialForm hn hR hp hpn q' (u + v) (u + v) -
        radialPotentialForm hn hR hp hpn q' (u - v) (u - v) := by
  simp only [map_add, map_sub, add_apply, sub_apply, radialPotentialForm_symm hn hR hp hpn q' v u]
  ring

private lemma tendsto_radialPotentialForm_of_weak_left {n : ℕ} {R M C : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → RadialH10 n R} {u₀ : RadialH10 n R}
    (hu_bd : ∀ i, ‖u i‖ ≤ C)
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ (RadialH10 n R) (u i)) atTop
      (𝓝 (toWeakSpace ℝ (RadialH10 n R) u₀))) (v : RadialH10 n R) :
    Tendsto (fun i ↦ radialPotentialForm hn hR hp hpn (q_seq (φ i)) (u i) v) atTop
      (𝓝 (radialPotentialForm hn hR hp hpn q u₀ v)) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  have hsq : ∀ (s : ℝ), Tendsto (fun i ↦ toWeakSpace ℝ (RadialH10 n R) (u i + s • v))
      atTop (𝓝 (toWeakSpace ℝ (RadialH10 n R) (u₀ + s • v))) →
      Tendsto (fun i ↦ radialPotentialForm hn hR hp hpn (q_seq (φ i)) (u i + s • v) (u i + s • v))
        atTop (𝓝 (radialPotentialForm hn hR hp hpn q (u₀ + s • v) (u₀ + s • v))) := by
    intro s hsw
    have hbd' : ∀ i, ‖u i + s • v‖ ≤ C + |s| * ‖v‖ := fun i ↦
      (norm_add_le _ _).trans (add_le_add (hu_bd i) (by rw [norm_smul, Real.norm_eq_abs]))
    simp only [radialPotentialForm_apply, radialSqLp_integral_eq hn hR hp hpn]
    exact tendsto_weak_potential_pair hbd hweak hφ
      (tendsto_radialSqLp_of_tendsto_weakSpace hn hR hp hpn hbd' hsw)
  have hdiff := ((hsq 1 (by simp only [map_add]; exact hw.add tendsto_const_nhds)).sub
    (hsq (-1) (by simp only [map_add]; exact hw.add tendsto_const_nhds))).const_mul (1 / 4 : ℝ)
  have heq0 : (1 / 4 : ℝ) *
      (radialPotentialForm hn hR hp hpn q (u₀ + (1 : ℝ) • v) (u₀ + (1 : ℝ) • v) -
        radialPotentialForm hn hR hp hpn q (u₀ + (-1 : ℝ) • v) (u₀ + (-1 : ℝ) • v)) =
      radialPotentialForm hn hR hp hpn q u₀ v := by
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg,
      ← radialPotentialForm_polar hn hR hp hpn q]; ring
  rw [heq0] at hdiff
  refine hdiff.congr fun i ↦ ?_
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg,
    ← radialPotentialForm_polar hn hR hp hpn (q_seq (φ i))]; ring

private lemma tendsto_radialPotentialForm_fixed {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) (u v : RadialH10 n R) :
    Tendsto (fun k ↦ radialPotentialForm hn hR hp hpn (q_seq k) u v) atTop
      (𝓝 (radialPotentialForm hn hR hp hpn q u v)) := by
  have hsq : ∀ w : RadialH10 n R, Tendsto (fun k ↦ radialPotentialForm hn hR hp hpn (q_seq k) w w)
      atTop (𝓝 (radialPotentialForm hn hR hp hpn q w w)) := fun w ↦ by
    simpa only [radialPotentialForm_apply, radialSqLp_integral_eq hn hR hp hpn] using
      hweak (radialSqLp hn hR hp hpn w)
  have hdiff := ((hsq (u + v)).sub (hsq (u - v))).const_mul (1 / 4 : ℝ)
  rw [show (1 / 4 : ℝ) * (radialPotentialForm hn hR hp hpn q (u + v) (u + v) -
      radialPotentialForm hn hR hp hpn q (u - v) (u - v)) =
      radialPotentialForm hn hR hp hpn q u v by
    rw [← radialPotentialForm_polar]; ring] at hdiff
  exact hdiff.congr fun k ↦ by rw [← radialPotentialForm_polar]; ring

private lemma isWeakRadialEigenSol_of_weak_limit {n : ℕ} {R M C : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → RadialH10 n R} {u₀ : RadialH10 n R}
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hu_bd : ∀ i, ‖u i‖ ≤ C)
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ (RadialH10 n R) (u i)) atTop
      (𝓝 (toWeakSpace ℝ (RadialH10 n R) u₀))) (hlam : Tendsto lam atTop (𝓝 lam₀))
    (heig : ∀ i, IsWeakRadialEigenSol hn hR hp hpn (q_seq (φ i)) (lam i) (u i)) :
    IsWeakRadialEigenSol hn hR hp hpn q lam₀ u₀ := by
  rw [isWeakRadialEigenSol_iff]; intro v
  have hdir : Tendsto (fun i ↦ radialDirichletForm n R (u i) v) atTop
      (𝓝 (radialDirichletForm n R u₀ v)) := by
    simpa only [radialDirichletForm_symm v] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (radialDirichletForm n R v)
  have hpot := tendsto_radialPotentialForm_of_weak_left hn hR hp hpn hbd hweak hφ hu_bd hw v
  have hJ := tendsto_compact_of_weakSpace (isCompactOperator_radialValL n R (by omega)) hu_bd hw
  have hLHS : Tendsto (fun i ↦ radialForm hn hR hp hpn (q_seq (φ i)) (u i) v) atTop
      (𝓝 (radialForm hn hR hp hpn q u₀ v)) := by
    simpa only [radialForm_apply, radialPotentialForm_apply] using hdir.add hpot
  exact tendsto_nhds_unique (hLHS.congr fun i ↦ isWeakRadialEigenSol_iff.mp (heig i) v)
    (hlam.mul (hJ.inner tendsto_const_nhds))

private lemma neg_bound_le_radialEigvalSeq {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q' : Lp ℝ p (radialMeasure n R)} (hqM : ‖q'‖ ≤ M) (l : ℕ) :
    -radialFormBoundConst n R p (1 / 2) M ≤ radialEigvalSeq hn hR hp hpn q' l := by
  let e := radialEigvalEigvec hn hR hp hpn q' l
  have hlow := radialForm_lower_bound hn hR hp hpn hqM e
  have heig := isWeakRadialEigenSol_iff.mp
    (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q' l) e
  rw [real_inner_self_eq_norm_sq, norm_radialValL_radialEigvalEigvec, one_pow, mul_one] at heig
  rw [norm_radialValL_radialEigvalEigvec, one_pow, mul_one, heig] at hlow
  linarith [radialDirichletForm_self_nonneg e]

private lemma norm_radialEigvec_le_of_eigval_le {n : ℕ} {R M B : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q' : Lp ℝ p (radialMeasure n R)} (hqM : ‖q'‖ ≤ M) {lam : ℝ} {u : RadialH10 n R}
    (hlam : lam ≤ B) (hnorm : ‖radialValL n R (by omega) u‖ = 1)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q' lam u) :
    ‖u‖ ≤ Real.sqrt (sphereArea n *
      (2 * (max B 0 + radialFormBoundConst n R p (1 / 2) M) + 1)) := by
  have hlow := radialForm_lower_bound hn hR hp hpn hqM u
  have heq := isWeakRadialEigenSol_iff.mp heig u
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at heq
  rw [hnorm, one_pow, mul_one, heq] at hlow
  have hdir : radialDirichletForm n R u u ≤
      2 * (max B 0 + radialFormBoundConst n R p (1 / 2) M) := by linarith [le_max_left B 0]
  refine (Real.sqrt_sq (norm_nonneg u)).symm.trans_le (Real.sqrt_le_sqrt ?_)
  rw [norm_sq_radialH10_eq (hn := by omega), hnorm, one_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (sphereArea_nonneg n)

/-! ### 2. Weak Sequential Continuity of Dirichlet Eigenvalues (`lem:weak-continuity`) -/

private lemma radialEigvalSeq_le_sum_upper {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q q' : Lp ℝ p (radialMeasure n R)) (k₀ : ℕ) :
    radialEigvalSeq hn hR hp hpn q' k₀ ≤ radialEigvalSeq hn hR hp hpn q k₀ +
      ∑ l : Fin (k₀ + 1), ∑ m : Fin (k₀ + 1),
        |radialPotentialForm hn hR hp hpn q'
            (radialEigvalEigvec hn hR hp hpn q l.1) (radialEigvalEigvec hn hR hp hpn q m.1) -
          radialPotentialForm hn hR hp hpn q
            (radialEigvalEigvec hn hR hp hpn q l.1) (radialEigvalEigvec hn hR hp hpn q m.1)| := by
  let J := radialValL n R (by omega)
  let e_q := radialEigvalEigvec hn hR hp hpn q
  let e_q' := radialEigvalEigvec hn hR hp hpn q'
  let Lq : (Fin (k₀ + 1) → ℝ) →ₗ[ℝ] RadialH10 n R :=
    { toFun := fun c ↦ ∑ l : Fin (k₀ + 1), c l • e_q l.1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum] }
  let T : (Fin (k₀ + 1) → ℝ) →ₗ[ℝ] (Fin k₀ → ℝ) :=
    { toFun := fun c m ↦ ⟪J (Lq c), J (e_q' m.1)⟫_ℝ
      map_add' := fun _ _ ↦ by ext m; simp [map_add, inner_add_left]
      map_smul' := fun _ _ ↦ by ext m; simp [map_smul, real_inner_smul_left] }
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simp))
  have hLq_apply : ∀ x, Lq x = ∑ l : Fin (k₀ + 1), x l • e_q l.1 := fun _ ↦ rfl
  have hJ_norm_sq : ∀ x : Fin (k₀ + 1) → ℝ, ‖J (Lq x)‖ ^ 2 = ∑ l : Fin (k₀ + 1), (x l) ^ 2 :=
    fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, hLq_apply, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, real_inner_smul_left, inner_sum]
      have hterm : ∀ m : Fin (k₀ + 1), ⟪J (e_q l.1), J (x m • e_q m.1)⟫_ℝ =
          if m = l then x l else 0 := fun m ↦ by
        rw [map_smul, real_inner_smul_right, inner_radialValL_radialEigvalEigvec]
        by_cases h : m = l
        · subst h; simp
        · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext heq).symm h),
            ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), mul_zero]
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ l) h]; ring
  have hJc_pos : 0 < ‖J (Lq c)‖ := by
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hc_ne
    have hsq_pos : 0 < ‖J (Lq c)‖ ^ 2 := (sq_pos_of_ne_zero hl₀).trans_le
      ((Finset.single_le_sum (fun l _ ↦ sq_nonneg (c l)) (Finset.mem_univ l₀)).trans_eq
        (hJ_norm_sq c).symm)
    exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq_pos
  let a : Fin (k₀ + 1) → ℝ := fun l ↦ ‖J (Lq c)‖⁻¹ * c l
  let w : RadialH10 n R := Lq a
  have hw_eq : w = ‖J (Lq c)‖⁻¹ • Lq c := by
    dsimp [w, a]; rw [hLq_apply, hLq_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]
  have hw_norm : ‖J w‖ = 1 := by
    rw [hw_eq, map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hJc_pos).le,
      inv_mul_cancel₀ hJc_pos.ne']
  have ha_sq : ∑ l : Fin (k₀ + 1), (a l) ^ 2 = 1 := by
    have h1 : ‖J (Lq a)‖ ^ 2 = 1 := by change ‖J w‖ ^ 2 = 1; rw [hw_norm, one_pow]
    linarith [hJ_norm_sq a]
  have ha_abs : ∀ l : Fin (k₀ + 1), |a l| ≤ 1 := fun l ↦ by
    have hsq : (a l) ^ 2 ≤ 1 :=
      ha_sq ▸ Finset.single_le_sum (fun m _ ↦ sq_nonneg (a m)) (Finset.mem_univ l)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hortho : ∀ l < k₀, ⟪J w, J (e_q' l)⟫_ℝ = 0 := fun l hl ↦ by
    have hc0 : T c ⟨l, hl⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨l, hl⟩
    rw [hw_eq, map_smul, real_inner_smul_left]; change ‖J (Lq c)‖⁻¹ * T c ⟨l, hl⟩ = 0
    rw [hc0, mul_zero]
  have hray := radialEigvalSeq_mul_norm_sq_le_of_ortho hn hR hp hpn q' k₀ w hortho
  rw [hw_norm, one_pow, mul_one] at hray
  have hform_q : radialForm hn hR hp hpn q w w ≤ radialEigvalSeq hn hR hp hpn q k₀ := by
    have he_form : ∀ l m : Fin (k₀ + 1),
        radialForm hn hR hp hpn q (e_q l.1) (e_q m.1) =
          if l = m then radialEigvalSeq hn hR hp hpn q l.1 else 0 := fun l m ↦ by
      rw [isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q l.1),
        inner_radialValL_radialEigvalEigvec]
      by_cases h : l = m
      · subst h; simp
      · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext heq) h),
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), mul_zero]
    have hquad : radialForm hn hR hp hpn q w w =
        ∑ l : Fin (k₀ + 1), (a l) ^ 2 * radialEigvalSeq hn hR hp hpn q l.1 := by
      dsimp only [w]; rw [hLq_apply, map_sum]
      simp only [sum_apply, map_sum, map_smul, smul_apply, smul_eq_mul, he_form]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hterm : ∀ x : Fin (k₀ + 1),
          a x * (if x = l then radialEigvalSeq hn hR hp hpn q x.1 else 0) =
            if x = l then a l * radialEigvalSeq hn hR hp hpn q l.1 else 0 := fun x ↦ by
        by_cases h : x = l <;> simp [h]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ l) h]; ring
    rw [hquad]
    calc ∑ l : Fin (k₀ + 1), (a l) ^ 2 * radialEigvalSeq hn hR hp hpn q l.1
        ≤ ∑ l : Fin (k₀ + 1), (a l) ^ 2 * radialEigvalSeq hn hR hp hpn q k₀ :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
            ((strictMono_radialEigvalSeq hn hR hp hpn q).monotone (Nat.le_of_lt_succ l.isLt))
            (sq_nonneg _)
      _ = radialEigvalSeq hn hR hp hpn q k₀ := by rw [← Finset.sum_mul, ha_sq, one_mul]
  have hdiff_le : radialForm hn hR hp hpn q' w w - radialForm hn hR hp hpn q w w ≤
      ∑ l : Fin (k₀ + 1), ∑ m : Fin (k₀ + 1),
        |radialPotentialForm hn hR hp hpn q' (e_q l.1) (e_q m.1) -
          radialPotentialForm hn hR hp hpn q (e_q l.1) (e_q m.1)| := by
    have hdiff_eq : radialForm hn hR hp hpn q' w w - radialForm hn hR hp hpn q w w =
        ∑ l : Fin (k₀ + 1), ∑ m : Fin (k₀ + 1), a l * a m *
          (radialPotentialForm hn hR hp hpn q' (e_q l.1) (e_q m.1) -
            radialPotentialForm hn hR hp hpn q (e_q l.1) (e_q m.1)) := by
      rw [radialForm_apply, radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn q',
        ← radialPotentialForm_apply hn hR hp hpn q, add_sub_add_left_eq_sub]
      dsimp only [w]; rw [hLq_apply]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [radialPotentialForm_symm hn hR hp hpn q' (e_q m.1) (e_q l.1),
        radialPotentialForm_symm hn hR hp hpn q (e_q m.1) (e_q l.1)]; ring
    rw [hdiff_eq]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    have h1 : |a l * a m| ≤ 1 := by
      rw [abs_mul]; nlinarith [ha_abs l, ha_abs m, abs_nonneg (a l), abs_nonneg (a m)]
    exact (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  linarith

private lemma exists_subseq_eigpair_tendsto {n : ℕ} {R M B : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} (hbd : ∀ k, ‖q_seq k‖ ≤ M) (k₀ : ℕ)
    {φ : ℕ → ℕ} (hlam_up : ∀ i, radialEigvalSeq hn hR hp hpn (q_seq (φ i)) k₀ ≤ B) :
    ∀ N ≤ k₀ + 1, ∃ (ψ : ℕ → ℕ) (μ : ℕ → ℝ) (E : ℕ → RadialH10 n R),
      StrictMono ψ ∧
      (∀ l < N, Tendsto (fun i ↦ radialEigvalSeq hn hR hp hpn (q_seq (φ (ψ i))) l)
        atTop (𝓝 (μ l))) ∧
      (∀ l < N, Tendsto (fun i ↦ toWeakSpace ℝ (RadialH10 n R)
        (radialEigvalEigvec hn hR hp hpn (q_seq (φ (ψ i))) l)) atTop
        (𝓝 (toWeakSpace ℝ (RadialH10 n R) (E l)))) := by
  intro N hN
  induction N with
  | zero => exact ⟨id, 0, 0, strictMono_id, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨ψ₀, μ₀, E₀, hψ₀, hlam₀, hE₀⟩ := ih (Nat.le_of_succ_le hN)
    have hNk₀ : N ≤ k₀ := Nat.lt_succ_iff.mp hN
    let lo : ℝ := -radialFormBoundConst n R p (1 / 2) M
    have hIcc : ∀ i, radialEigvalSeq hn hR hp hpn (q_seq (φ (ψ₀ i))) N ∈ Icc lo B := fun i ↦
      ⟨neg_bound_le_radialEigvalSeq hn hR hp hpn (hbd _) N,
        ((strictMono_radialEigvalSeq hn hR hp hpn _).monotone hNk₀).trans (hlam_up _)⟩
    obtain ⟨m_N, _, η₁, hη₁, hm_lim⟩ := isCompact_Icc.tendsto_subseq hIcc
    let Cnorm : ℝ := Real.sqrt (sphereArea n *
      (2 * (max B 0 + radialFormBoundConst n R p (1 / 2) M) + 1))
    obtain ⟨w_N, η₂, hη₂, hw_lim⟩ := exists_subseq_weak_radialH10
      (u := fun i ↦ radialEigvalEigvec hn hR hp hpn (q_seq (φ (ψ₀ (η₁ i)))) N) fun i ↦
        norm_radialEigvec_le_of_eigval_le hn hR hp hpn (hbd _)
          (((strictMono_radialEigvalSeq hn hR hp hpn _).monotone hNk₀).trans (hlam_up _))
          (norm_radialValL_radialEigvalEigvec hn hR hp hpn _ N)
          (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn _ N)
    refine ⟨ψ₀ ∘ η₁ ∘ η₂, fun l ↦ if l = N then m_N else μ₀ l,
      fun l ↦ if l = N then w_N else E₀ l, hψ₀.comp (hη₁.comp hη₂), fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl <;> dsimp only <;>
        split_ifs with h <;> first | omega | exact hm_lim.comp hη₂.tendsto_atTop |
          exact (hlam₀ l hl').comp (hη₁.comp hη₂).tendsto_atTop
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl <;> dsimp only <;>
        split_ifs with h <;> first | omega | exact hw_lim |
          exact (hE₀ l hl').comp (hη₁.comp hη₂).tendsto_atTop

/-- **Weak sequential continuity of Dirichlet eigenvalues**:
if `‖q_seq k‖ ≤ M` and `q_seq k ⇀ q` against `L^{p†}_w(0, R)`, then
`radialEigvalSeq (q_seq k) k₀ → radialEigvalSeq q k₀` for every `k₀ : ℕ`. -/
theorem tendsto_radialEigvalSeq_of_weak {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) (k₀ : ℕ) :
    Tendsto (fun k ↦ radialEigvalSeq hn hR hp hpn (q_seq k) k₀) atTop
      (𝓝 (radialEigvalSeq hn hR hp hpn q k₀)) := by
  let e_q := radialEigvalEigvec hn hR hp hpn q
  let D : ℕ → ℝ := fun k ↦ ∑ l : Fin (k₀ + 1), ∑ m : Fin (k₀ + 1),
    |radialPotentialForm hn hR hp hpn (q_seq k) (e_q l.1) (e_q m.1) -
      radialPotentialForm hn hR hp hpn q (e_q l.1) (e_q m.1)|
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    have hterm : ∀ l m : Fin (k₀ + 1),
        Tendsto (fun k ↦ |radialPotentialForm hn hR hp hpn (q_seq k) (e_q l.1) (e_q m.1) -
          radialPotentialForm hn hR hp hpn q (e_q l.1) (e_q m.1)|) atTop (𝓝 0) := fun l m ↦ by
      simpa only [sub_self, abs_zero] using
        ((tendsto_radialPotentialForm_fixed hn hR hp hpn hweak (e_q l.1) (e_q m.1)).sub_const
          (radialPotentialForm hn hR hp hpn q (e_q l.1) (e_q m.1))).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun l _ ↦
      tendsto_finsetSum Finset.univ fun m _ ↦ hterm l m
  have hup : ∀ ε > 0, ∀ᶠ k in atTop,
      radialEigvalSeq hn hR hp hpn (q_seq k) k₀ ≤ radialEigvalSeq hn hR hp hpn q k₀ + ε := by
    intro ε hε
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hD_lim ε hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hk
    linarith [radialEigvalSeq_le_sum_upper hn hR hp hpn q (q_seq k) k₀]
  have hlow : ∀ ε > 0, ∀ᶠ k in atTop,
      radialEigvalSeq hn hR hp hpn q k₀ - ε ≤ radialEigvalSeq hn hR hp hpn (q_seq k) k₀ := by
    intro ε hε
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hnot
    let B := radialEigvalSeq hn hR hp hpn q k₀
    have hlam_up : ∀ i, radialEigvalSeq hn hR hp hpn (q_seq (φ i)) k₀ ≤ B := fun i ↦
      (not_le.mp (hφ_lt i)).le.trans (sub_le_self B hε.le)
    obtain ⟨ψ, μ, E, hψ_mono, hμ_lim, hE_lim⟩ := exists_subseq_eigpair_tendsto hn hR hp hpn
      hbd k₀ hlam_up (k₀ + 1) le_rfl
    let ρ : ℕ → ℕ := φ ∘ ψ
    have hρ_mono : StrictMono ρ := hφ_mono.comp hψ_mono
    let Cnorm : ℝ := Real.sqrt (sphereArea n *
      (2 * (max B 0 + radialFormBoundConst n R p (1 / 2) M) + 1))
    have hE_bd : ∀ l ≤ k₀, ∀ i,
        ‖radialEigvalEigvec hn hR hp hpn (q_seq (ρ i)) l‖ ≤ Cnorm := fun l hl i ↦
      norm_radialEigvec_le_of_eigval_le hn hR hp hpn (hbd _)
        (((strictMono_radialEigvalSeq hn hR hp hpn _).monotone hl).trans (hlam_up _))
        (norm_radialValL_radialEigvalEigvec hn hR hp hpn _ l)
        (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn _ l)
    let J := radialValL n R (by omega)
    have hJ_lim : ∀ l ≤ k₀, Tendsto (fun i ↦ J (radialEigvalEigvec hn hR hp hpn (q_seq (ρ i)) l))
        atTop (𝓝 (J (E l))) := fun l hl ↦
      tendsto_compact_of_weakSpace (isCompactOperator_radialValL n R (by omega))
        (hE_bd l hl) (hE_lim l (Nat.lt_succ_of_le hl))
    have hE_norm : ∀ l ≤ k₀, ‖J (E l)‖ = 1 := fun l hl ↦ tendsto_nhds_unique
      (hJ_lim l hl).norm (tendsto_const_nhds.congr fun i ↦
        (norm_radialValL_radialEigvalEigvec hn hR hp hpn (q_seq (ρ i)) l).symm)
    have hE_ne : ∀ l ≤ k₀, E l ≠ 0 := fun l hl h0 ↦ by simpa [h0] using hE_norm l hl
    have hE_ortho : ∀ {l₁ l₂ : ℕ}, l₁ ≤ k₀ → l₂ ≤ k₀ → l₁ ≠ l₂ →
        ⟪J (E l₁), J (E l₂)⟫_ℝ = 0 := fun {l₁ l₂} hl₁ hl₂ hne ↦
      tendsto_nhds_unique ((hJ_lim l₁ hl₁).inner (hJ_lim l₂ hl₂))
        (tendsto_const_nhds.congr fun i ↦ by
          rw [inner_radialValL_radialEigvalEigvec, ite_eq_right_iff.mpr fun h ↦ absurd h hne])
    have hE_eig : ∀ l ≤ k₀, IsWeakRadialEigenSol hn hR hp hpn q (μ l) (E l) := fun l hl ↦
      isWeakRadialEigenSol_of_weak_limit hn hR hp hpn hbd hweak hρ_mono (hE_bd l hl)
        (hE_lim l (Nat.lt_succ_of_le hl)) (hμ_lim l (Nat.lt_succ_of_le hl))
        (fun i ↦ isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn (q_seq (ρ i)) l)
    have hμ_mono : ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → l₂ ≤ k₀ → μ l₁ ≤ μ l₂ := fun h12 h2 ↦
      le_of_tendsto_of_tendsto (hμ_lim _ (Nat.lt_succ_of_le (h12.trans h2)))
        (hμ_lim _ (Nat.lt_succ_of_le h2))
        (Eventually.of_forall fun i ↦ (strictMono_radialEigvalSeq hn hR hp hpn _).monotone h12)
    have hμ_strict : ∀ {l₁ l₂ : ℕ}, l₁ < l₂ → l₂ ≤ k₀ → μ l₁ < μ l₂ := fun h12 h2 ↦ by
      refine lt_of_le_of_ne (hμ_mono h12.le h2) fun heq ↦ ?_
      have he1 := hE_eig _ (h12.le.trans h2); rw [heq] at he1
      obtain ⟨c, hc⟩ := radial_eigenvalue_simple he1 (hE_ne _ (h12.le.trans h2)) (hE_eig _ h2)
      have h1 := hE_norm _ h2; have h2' := hE_ortho (h12.le.trans h2) h2 h12.ne
      rw [hc, map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hE_norm _ (h12.le.trans h2), one_pow, mul_one] at h2'
      rw [hc, h2', zero_smul, map_zero, norm_zero] at h1; norm_num at h1
    choose idx hidx using fun l : {l // l ≤ k₀} ↦
      mem_range_radialEigvalSeq_of_isWeakRadialEigenSol hn hR hp hpn
        (hE_ne l.1 l.2) (hE_eig l.1 l.2)
    have hidx_le : ∀ l (hl : l ≤ k₀), l ≤ idx ⟨l, hl⟩ := by
      intro l; induction l with
      | zero => intro _; exact Nat.zero_le _
      | succ l ih =>
        intro hl
        have hlt_seq : radialEigvalSeq hn hR hp hpn q (idx ⟨l, Nat.le_of_succ_le hl⟩) <
            radialEigvalSeq hn hR hp hpn q (idx ⟨l + 1, hl⟩) := by
          rw [hidx, hidx]; exact hμ_strict (Nat.lt_succ_self l) hl
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hl)).trans_lt
          ((strictMono_radialEigvalSeq hn hR hp hpn q).lt_iff_lt.mp hlt_seq))
    have hk₀_le : B ≤ μ k₀ := by
      rw [← hidx ⟨k₀, le_rfl⟩]
      exact (strictMono_radialEigvalSeq hn hR hp hpn q).monotone (hidx_le k₀ le_rfl)
    have hμ_lt : μ k₀ ≤ B - ε := le_of_tendsto (hμ_lim k₀ (Nat.lt_succ_self k₀))
      (Eventually.of_forall fun i ↦ (not_le.mp (hφ_lt (ψ i))).le)
    linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hup (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlow (ε / 2) (half_pos hε))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ k ((le_max_right N₁ N₂).trans hk)],
    by linarith [hN₁ k ((le_max_left N₁ N₂).trans hk)]⟩

/-- Weak sequential continuity of `1`-indexed Dirichlet eigenvalues `radialEigval` under
uniform `L^p_w` bounds and weak convergence. -/
theorem tendsto_radialEigval_of_weak {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    Tendsto (fun k ↦ radialEigval hn hR hp hpn (q_seq k) m) atTop
      (𝓝 (radialEigval hn hR hp hpn q m)) := by
  simp only [radialEigval_def]
  exact tendsto_radialEigvalSeq_of_weak hn hR hp hpn hbd hweak (m - 1)

/-! ### 3. Strong `H¹`, `L²_w`, and `C¹([a, R])` Convergence of Canonical Eigenfunctions -/

private lemma radialEigDerivRep_smul_of_eigen' {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u)
    (c : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    radialEigDerivRep n R (by omega) (c • u) r = c * radialEigDerivRep n R (by omega) u r := by
  have hu' : IsWeakRadialInhomSol hn hR hp hpn q (fun _ ↦ 0) lam u := by
    rwa [isWeakRadialEigenSol_def] at hu
  have hcu' : IsWeakRadialInhomSol hn hR hp hpn q (fun _ ↦ 0) lam (c • u) := by
    have hcu := hu.smul c; rwa [isWeakRadialEigenSol_def] at hcu
  rw [radialEigDerivRep_apply, radialEigDerivRep_apply]
  exact (uniqueDiffOn_Ioc 0 R r hr).eq_deriv (Ioc 0 R)
    (hcu'.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _) hr)
    (((hu'.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _) hr).const_mul c).congr
      (fun s _ ↦ radialRep_smul c u s) (radialRep_smul c u r))

/-- Strong `H¹_{w,R}(0, R)` convergence of the canonical normalized eigenfunctions `radialEigFun`:
if `‖q_seq k‖ ≤ M` and `q_seq k ⇀ q` against `L^{p†}_w(0, R)`, then
`radialEigFun (q_seq k) m → radialEigFun q m` in `RadialH10 n R`. -/
theorem tendsto_radialEigFun_of_weak {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    Tendsto (fun k ↦ radialEigFun hn hR hp hpn (q_seq k) m) atTop
      (𝓝 (radialEigFun hn hR hp hpn q m)) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  let lam : ℕ → ℝ := fun k ↦ radialEigval hn hR hp hpn (q_seq k) m
  let lam₀ : ℝ := radialEigval hn hR hp hpn q m
  let u : ℕ → RadialH10 n R := fun k ↦ radialEigFun hn hR hp hpn (q_seq k) m
  let u₀ : RadialH10 n R := radialEigFun hn hR hp hpn q m
  have hlam : Tendsto lam atTop (𝓝 lam₀) := tendsto_radialEigval_of_weak hn hR hp hpn m hbd hweak
  obtain ⟨B, hB⟩ := abs_bdd_of_tendsto hlam
  let Cnorm : ℝ := Real.sqrt (sphereArea n *
    (2 * (max B 0 + radialFormBoundConst n R p (1 / 2) M) + 1))
  have hu_bd : ∀ k, ‖u k‖ ≤ Cnorm := fun k ↦
    norm_radialEigvec_le_of_eigval_le hn hR hp hpn (hbd k) (le_of_abs_le (hB k))
      (norm_radialValL_radialEigFun hn hR hp hpn (q_seq k) m)
      (isWeakRadialEigenSol_radialEigFun hn hR hp hpn (q_seq k) m)
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ, hφ_ge⟩ := Filter.extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
  obtain ⟨w₀, ψ, hψ, hw⟩ := exists_subseq_weak_radialH10 (u := fun i ↦ u (φ i)) fun i ↦ hu_bd (φ i)
  let ρ : ℕ → ℕ := φ ∘ ψ
  have hρ : StrictMono ρ := hφ.comp hψ
  have hw_eig : IsWeakRadialEigenSol hn hR hp hpn q lam₀ w₀ :=
    isWeakRadialEigenSol_of_weak_limit hn hR hp hpn hbd hweak hρ (fun i ↦ hu_bd (ρ i)) hw
      (hlam.comp hρ.tendsto_atTop) fun i ↦ isWeakRadialEigenSol_radialEigFun hn hR hp hpn _ m
  have hJ_lim : Tendsto (fun i ↦ radialValL n R (by omega) (u (ρ i))) atTop
      (𝓝 (radialValL n R (by omega) w₀)) :=
    tendsto_compact_of_weakSpace (isCompactOperator_radialValL n R (by omega))
      (fun i ↦ hu_bd (ρ i)) hw
  have hw_norm : ‖radialValL n R (by omega) w₀‖ = 1 := tendsto_nhds_unique hJ_lim.norm
    (tendsto_const_nhds.congr fun i ↦
      (norm_radialValL_radialEigFun hn hR hp hpn (q_seq (ρ i)) m).symm)
  obtain ⟨c, hc⟩ := radial_eigenvalue_simple (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
    (radialEigFun_ne_zero hn hR hp hpn q m) hw_eig
  have hc_abs : |c| = 1 := by
    have h := hw_norm
    rwa [hc, map_smul, norm_smul, Real.norm_eq_abs, norm_radialValL_radialEigFun, mul_one] at h
  have hd_unif := tendstoUniformlyOn_radialEigDerivRep_of_weakSpace hn hR hp hpn (half_pos hR)
    (fun i ↦ hbd (ρ i)) (hlam.comp hρ.tendsto_atTop)
    (fun i ↦ isWeakRadialEigenSol_radialEigFun hn hR hp hpn (q_seq (ρ i)) m) hw_eig hw
  have hd_nonneg : 0 ≤ (-1 : ℝ) ^ m * radialEigDerivRep n R (by omega) w₀ R :=
    ge_of_tendsto ((tendsto_const_nhds (x := (-1 : ℝ) ^ m)).mul
      (hd_unif.tendsto_at ⟨(half_lt_self hR).le, le_rfl⟩))
      (Eventually.of_forall fun i ↦
        (radialEigDerivRep_R_radialEigFun_sign hn hR hp hpn (q_seq (ρ i)) m).le)
  have hs0 := radialEigDerivRep_R_radialEigFun_sign hn hR hp hpn q m
  have hc_one : c = 1 := by
    rcases (abs_eq zero_le_one).mp hc_abs with rfl | rfl
    · rfl
    · exfalso
      rw [hc, radialEigDerivRep_smul_of_eigen' hn hR hp hpn
        (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m) (-1) ⟨hR, le_rfl⟩] at hd_nonneg
      linarith
  have hw_eq : w₀ = u₀ := by rw [hc, hc_one, one_smul]
  rw [hw_eq] at hw
  have hpot_lim : Tendsto (fun i ↦ radialPotentialForm hn hR hp hpn (q_seq (ρ i)) (u (ρ i))
      (u (ρ i))) atTop (𝓝 (radialPotentialForm hn hR hp hpn q u₀ u₀)) := by
    simp only [radialPotentialForm_apply, radialSqLp_integral_eq hn hR hp hpn]
    exact tendsto_weak_potential_pair hbd hweak hρ
      (tendsto_radialSqLp_of_tendsto_weakSpace hn hR hp hpn (fun i ↦ hu_bd (ρ i)) hw)
  have hdir_lim : Tendsto (fun i ↦ radialDirichletForm n R (u (ρ i)) (u (ρ i))) atTop
      (𝓝 (radialDirichletForm n R u₀ u₀)) := by
    have heq_i : ∀ i, radialDirichletForm n R (u (ρ i)) (u (ρ i)) =
        lam (ρ i) - radialPotentialForm hn hR hp hpn (q_seq (ρ i)) (u (ρ i)) (u (ρ i)) := by
      intro i
      have h := isWeakRadialEigenSol_iff.mp
        (isWeakRadialEigenSol_radialEigFun hn hR hp hpn (q_seq (ρ i)) m) (u (ρ i))
      rw [radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn, real_inner_self_eq_norm_sq,
        norm_radialValL_radialEigFun, one_pow, mul_one] at h; linarith
    have heq_0 : radialDirichletForm n R u₀ u₀ =
        lam₀ - radialPotentialForm hn hR hp hpn q u₀ u₀ := by
      have h := isWeakRadialEigenSol_iff.mp
        (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m) u₀
      rw [radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn, real_inner_self_eq_norm_sq,
        norm_radialValL_radialEigFun, one_pow, mul_one] at h; linarith
    rw [heq_0]
    exact ((hlam.comp hρ.tendsto_atTop).sub hpot_lim).congr fun i ↦ (heq_i i).symm
  have hnorm_sq : Tendsto (fun i ↦ ‖u (ρ i)‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) := by
    have hn1 : 1 ≤ n := by omega
    simp_rw [norm_sq_radialH10_eq (hn := hn1), u, u₀, norm_radialValL_radialEigFun, one_pow]
    exact tendsto_const_nhds.mul (hdir_lim.add tendsto_const_nhds)
  have hinner : Tendsto (fun i ↦ ⟪u (ρ i), u₀⟫_ℝ) atTop (𝓝 (‖u₀‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
      (InnerProductSpace.toDual ℝ (RadialH10 n R) u₀) |>.congr fun i ↦ by
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]; rfl
  have hdiff_sq : Tendsto (fun i ↦ ‖u (ρ i) - u₀‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (hnorm_sq.sub (hinner.const_mul 2)).add (tendsto_const_nhds (x := ‖u₀‖ ^ 2))
    rw [show ‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2 = (0 : ℝ) by ring] at h1
    exact h1.congr fun i ↦ by rw [norm_sub_sq_real]
  have hconv : Tendsto (fun i ↦ u (ρ i)) atTop (𝓝 u₀) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hdiff_sq).congr fun i ↦
        Real.sqrt_sq (norm_nonneg _))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
  exact ((hN N le_rfl).trans_le (hφ_ge (ψ N))).false

/-- Strong `L²_w(0, R)` convergence of canonical normalized eigenfunctions
`radialValL (radialEigFun (q_seq k) m) → radialValL (radialEigFun q m)`. -/
theorem tendsto_radialValL_radialEigFun_of_weak {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    Tendsto (fun k ↦ radialValL n R (by omega) (radialEigFun hn hR hp hpn (q_seq k) m)) atTop
      (𝓝 (radialValL n R (by omega) (radialEigFun hn hR hp hpn q m))) :=
  ((radialValL n R (by omega)).continuous.tendsto _).comp
    (tendsto_radialEigFun_of_weak hn hR hp hpn m hbd hweak)

/-- Uniform convergence of `radialRep (radialEigFun (q_seq k) m)` on `[a, R]` for all `0 < a`. -/
theorem tendstoUniformlyOn_radialRep_radialEigFun_of_weak {n : ℕ} {R M a : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (ha : 0 < a)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    TendstoUniformlyOn
      (fun k r ↦ radialRep n R (by omega) (radialEigFun hn hR hp hpn (q_seq k) m) r)
      (radialRep n R (by omega) (radialEigFun hn hR hp hpn q m)) atTop (Icc a R) :=
  tendstoUniformlyOn_radialRep_of_tendsto ha (tendsto_radialEigFun_of_weak hn hR hp hpn m hbd hweak)

/-- Uniform `C¹([a, R])` convergence of derivatives `radialEigDerivRep (radialEigFun (q_seq k) m)`
on `[a, R]` for all `0 < a`. -/
theorem tendstoUniformlyOn_radialEigDerivRep_radialEigFun_of_weak {n : ℕ} {R M a : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (ha : 0 < a)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    TendstoUniformlyOn
      (fun k r ↦ radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn (q_seq k) m) r)
      (radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m)) atTop (Icc a R) :=
  tendstoUniformlyOn_radialEigDerivRep_of_tendsto hn hR hp hpn ha hbd
    (tendsto_radialEigval_of_weak hn hR hp hpn m hbd hweak)
    (fun k ↦ isWeakRadialEigenSol_radialEigFun hn hR hp hpn (q_seq k) m)
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
    (tendsto_radialEigFun_of_weak hn hR hp hpn m hbd hweak)

/-! ### 4. Nodal Convergence, Weak-Space Wrappers, Strong Continuity, and Weak Closedness -/

/-- Weak sequential continuity of all interior nodal radii `nodalVec` (`T_m(q_seq k) → T_m(q)`). -/
theorem tendsto_nodalVec_of_weak {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    Tendsto (fun k ↦ nodalVec hn hR hp hpn (q_seq k) m) atTop
      (𝓝 (nodalVec hn hR hp hpn q m)) := by
  rcases lt_or_ge m 2 with hm2 | hm2
  · rw [tendsto_pi_nhds]; intro j; exact absurd j.isLt (by omega)
  have hm1 : 1 ≤ m := by omega
  let τ := nodalVec hn hR hp hpn q m
  let t : Fin (m + 1) → ℝ := fun i ↦
    if hi0 : i.1 = 0 then 0 else if him : i.1 = m then R else τ ⟨i.1 - 1, by omega⟩
  have ht_mono : StrictMono t := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    dsimp [t]; split_ifs <;> try omega
    · exact (nodalRadius_apply hn hR hp hpn q m _ ▸ nodalRadius_mem_Ioo hn hR hp hpn q m _).1
    · exact (nodalRadius_apply hn hR hp hpn q m _ ▸ nodalRadius_mem_Ioo hn hR hp hpn q m _).2
    · exact strictMono_nodalVec hn hR hp hpn q m (Fin.mk_lt_mk.mpr (by omega))
  have ht_nodal : ∀ j : Fin (m - 1), t ⟨j.1 + 1, by omega⟩ = τ j := fun j ↦ by
    dsimp [t]; split_ifs <;> first | omega | rfl
  have ht_gap : ∀ i : Fin m, 0 < t i.succ - t i.castSucc := fun i ↦
    sub_pos.mpr (ht_mono (Fin.castSucc_lt_succ_iff.mpr le_rfl))
  rw [tendsto_pi_nhds]; intro j₀; rw [Metric.tendsto_atTop]; intro ε hε
  let gmin : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
    fun i ↦ (t i.succ - t i.castSucc) / 3
  have hgmin : 0 < gmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (ht_gap i) (by norm_num)
  let δ : ℝ := min ε gmin; have hδ : 0 < δ := lt_min hε hgmin
  have hδ_gap : ∀ i : Fin m, 2 * δ < t i.succ - t i.castSucc := fun i ↦ by
    have hle : δ ≤ (t i.succ - t i.castSucc) / 3 :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    linarith [ht_gap i]
  let l : Fin (m - 1) → ℝ := fun j ↦ τ j - δ
  let r : Fin (m - 1) → ℝ := fun j ↦ τ j + δ
  have hl_mem : ∀ j : Fin (m - 1),
      l j ∈ Ioo (t (⟨j.1, by omega⟩ : Fin m).castSucc)
        (t (⟨j.1, by omega⟩ : Fin m).succ) := fun j ↦ by
    let idx : Fin m := ⟨j.1, by omega⟩
    have heq : t idx.succ = τ j := by
      rw [show idx.succ = ⟨j.1 + 1, by omega⟩ from rfl, ht_nodal j]
    have hg := hδ_gap idx; change l j ∈ Ioo (t idx.castSucc) (t idx.succ)
    exact ⟨by dsimp [l]; linarith, by dsimp [l]; linarith⟩
  have hr_mem : ∀ j : Fin (m - 1),
      r j ∈ Ioo (t (⟨j.1 + 1, by omega⟩ : Fin m).castSucc)
        (t (⟨j.1 + 1, by omega⟩ : Fin m).succ) := fun j ↦ by
    let idx : Fin m := ⟨j.1 + 1, by omega⟩
    have heq : t idx.castSucc = τ j := by
      rw [show idx.castSucc = ⟨j.1 + 1, by omega⟩ from rfl, ht_nodal j]
    have hg := hδ_gap idx; change r j ∈ Ioo (t idx.castSucc) (t idx.succ)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have h0_lt_l : ∀ j : Fin (m - 1), 0 < l j := fun j ↦ by
    have h0t : (0 : ℝ) ≤ t (⟨j.1, by omega⟩ : Fin m).castSucc := by
      rw [← show t 0 = 0 from rfl]; exact ht_mono.monotone (Fin.zero_le _)
    exact h0t.trans_lt (hl_mem j).1
  have hr_lt_R : ∀ j : Fin (m - 1), r j < R := fun j ↦ by
    have htR : t (Fin.last m) = R := by
      dsimp [t]; split_ifs with h0 hm'
      · exact absurd h0 (by omega)
      · rfl
      · exact absurd rfl hm'
    exact (hr_mem j).2.trans_le (htR ▸ ht_mono.monotone (Fin.le_last _))
  let E := radialEigFun hn hR hp hpn q m
  let Ek : ℕ → RadialH10 n R := fun k ↦ radialEigFun hn hR hp hpn (q_seq k) m
  have hl_sgn : ∀ j : Fin (m - 1), 0 < (-1 : ℝ) ^ j.1 * radialRep n R (by omega) E (l j) :=
    fun j ↦ radialRep_radialEigFun_sign_on_subinterval hn hR hp hpn q hm1
      ⟨j.1, by omega⟩ (l j) (by simpa only [nodalRadius_apply] using hl_mem j)
  have hr_sgn : ∀ j : Fin (m - 1), (-1 : ℝ) ^ j.1 * radialRep n R (by omega) E (r j) < 0 :=
    fun j ↦ by
      have h := radialRep_radialEigFun_sign_on_subinterval hn hR hp hpn q hm1
        ⟨j.1 + 1, by omega⟩ (r j) (by simpa only [nodalRadius_apply] using hr_mem j)
      rw [Fin.val_mk, pow_succ, mul_neg_one, neg_mul] at h; exact neg_pos.mp h
  let a₀ : ℝ := l ⟨0, by omega⟩; have ha₀ : 0 < a₀ := h0_lt_l ⟨0, by omega⟩
  have hunif := tendstoUniformlyOn_radialRep_radialEigFun_of_weak hn hR hp hpn m ha₀ hbd hweak
  have h0j : ∀ j : Fin (m - 1), τ ⟨0, by omega⟩ ≤ τ j := fun j ↦
    (strictMono_nodalVec hn hR hp hpn q m).monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  have hl_Icc : ∀ j : Fin (m - 1), l j ∈ Icc a₀ R := fun j ↦
    ⟨by dsimp [a₀, l]; linarith [h0j j], by dsimp [l]; linarith [hr_lt_R j, hδ]⟩
  have hr_Icc : ∀ j : Fin (m - 1), r j ∈ Icc a₀ R := fun j ↦
    ⟨by dsimp [a₀, l, r]; linarith [h0j j, hδ], (hr_lt_R j).le⟩
  have hev_all : ∀ᶠ k in atTop, ∀ j : Fin (m - 1),
      0 < (-1 : ℝ) ^ j.1 * radialRep n R (by omega) (Ek k) (l j) ∧
        (-1 : ℝ) ^ j.1 * radialRep n R (by omega) (Ek k) (r j) < 0 :=
    Filter.eventually_all.mpr fun j ↦
      ((tendsto_const_nhds.mul (hunif.tendsto_at (hl_Icc j))).eventually
        (Ioi_mem_nhds (hl_sgn j))).and
      ((tendsto_const_nhds.mul (hunif.tendsto_at (hr_Icc j))).eventually
        (Iio_mem_nhds (hr_sgn j)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_all
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hex : ∀ j : Fin (m - 1), ∃ z ∈ Ioo (l j) (r j),
      radialRep n R (by omega) (Ek k) z = 0 := fun j ↦ by
    obtain ⟨hl_k, hr_k⟩ := hK₀ k hk j
    have hcont : ContinuousOn (fun s ↦ (-1 : ℝ) ^ j.1 * radialRep n R (by omega) (Ek k) s)
        (Icc (l j) (r j)) :=
      continuousOn_const.mul ((continuousOn_radialRep (Ek k)).mono fun s hs ↦
        ⟨(h0_lt_l j).trans_le hs.1, hs.2.trans (hr_lt_R j).le⟩)
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (by dsimp [l, r]; linarith) hcont
      ⟨hr_k.le, hl_k.le⟩
    have hz_val : radialRep n R (by omega) (Ek k) z = 0 :=
      (mul_eq_zero.mp hz_eq).resolve_left (pow_ne_zero _ (by norm_num))
    exact ⟨z, ⟨lt_of_le_of_ne hz_mem.1 fun h ↦ hl_k.ne (by simpa [← h, hz_val] using hz_eq),
      lt_of_le_of_ne hz_mem.2 fun h ↦ hr_k.ne (by simpa [h, hz_val] using hz_eq)⟩, hz_val⟩
  choose z hz_mem hz_eq using hex
  have hz_mono : StrictMono z := fun j₁ j₂ h12 ↦ by
    have hj1' : j₁.1 + 1 < m := by have := j₂.isLt; have : j₁.1 < j₂.1 := h12; omega
    let idx : Fin m := ⟨j₁.1 + 1, hj1'⟩; have hgap := hδ_gap idx
    have heq1 : t idx.castSucc = τ j₁ := by
      rw [show idx.castSucc = ⟨j₁.1 + 1, by omega⟩ from rfl, ht_nodal j₁]
    have heq2 : t idx.succ = τ ⟨j₁.1 + 1, by omega⟩ := by
      rw [show idx.succ = ⟨j₁.1 + 2, by omega⟩ from rfl, ht_nodal ⟨j₁.1 + 1, by omega⟩]
    have hmonoτ : τ ⟨j₁.1 + 1, by omega⟩ ≤ τ j₂ :=
      (strictMono_nodalVec hn hR hp hpn q m).monotone (Fin.mk_le_mk.mpr h12)
    have hr_lt_l : r j₁ < l j₂ := by dsimp [r, l]; linarith
    exact (hz_mem j₁).2.trans (hr_lt_l.trans (hz_mem j₂).1)
  let hfin := finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
    (radialEigFun_ne_zero hn hR hp hpn (q_seq k) m)
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn (q_seq k) m)
  have hcard : hfin.toFinset.card = m - 1 :=
    (Set.ncard_eq_toFinset_card _ hfin).symm.trans (zeroCount_radialEigFun hn hR hp hpn (q_seq k) m)
  have hz_fin : ∀ j : Fin (m - 1), z j ∈ hfin.toFinset := fun j ↦
    hfin.mem_toFinset.mpr ⟨⟨(h0_lt_l j).trans (hz_mem j).1, (hz_mem j).2.trans (hr_lt_R j)⟩,
      hz_eq j⟩
  have hvec_eq : nodalVec hn hR hp hpn (q_seq k) m = z := by
    rw [nodalVec_def hn hR hp hpn (q_seq k) hm1]
    exact (Finset.orderEmbOfFin_unique hcard hz_fin hz_mono).symm
  rw [hvec_eq, Real.dist_eq, abs_lt]
  have h1 := (hz_mem j₀).1; have h2 := (hz_mem j₀).2; dsimp only [l, r] at h1 h2
  have hδε : δ ≤ ε := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

/-- Weak sequential continuity of each individual interior nodal radius `nodalRadius`. -/
theorem tendsto_nodalRadius_of_weak {n : ℕ} {R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (j : Fin (m - 1))
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    Tendsto (fun k ↦ nodalRadius hn hR hp hpn (q_seq k) m j) atTop
      (𝓝 (nodalRadius hn hR hp hpn q m j)) := by
  simp only [nodalRadius_apply]
  exact (continuous_apply j).continuousAt.tendsto.comp
    (tendsto_nodalVec_of_weak hn hR hp hpn m hbd hweak)

private lemma weak_hyp_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hweak : let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q))) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    ∃ M : ℝ, (∀ k, ‖q_seq k‖ ≤ M) ∧
      ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
        Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
          (𝓝 (∫ r, q r * g r ∂(radialMeasure n R))) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  refine ⟨M, fun k ↦ hM _ ⟨k, rfl⟩, fun g ↦ ?_⟩
  simpa only [Lp.toDual_apply, mul_comm (g _)] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      (Lp.toDual ℝ (radialMeasure n R) (ENNReal.conjExponent p) p g)

/-- Weak sequential continuity of `radialEigvalSeq` wrt `WeakSpace ℝ (Lp ℝ p (radialMeasure n R))`.
-/
theorem tendsto_radialEigvalSeq_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (k₀ : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q)) →
    Tendsto (fun k ↦ radialEigvalSeq hn hR hp hpn (q_seq k) k₀) atTop
      (𝓝 (radialEigvalSeq hn hR hp hpn q k₀)) := by
  intro _ hweak; obtain ⟨_, hbd, hw⟩ := weak_hyp_of_tendsto_weakSpace hn hp hpn hweak
  exact tendsto_radialEigvalSeq_of_weak hn hR hp hpn hbd hw k₀

/-- Weak sequential continuity of `radialEigval` wrt `WeakSpace ℝ (Lp ℝ p (radialMeasure n R))`. -/
theorem tendsto_radialEigval_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q)) →
    Tendsto (fun k ↦ radialEigval hn hR hp hpn (q_seq k) m) atTop
      (𝓝 (radialEigval hn hR hp hpn q m)) := by
  intro _ hweak; obtain ⟨_, hbd, hw⟩ := weak_hyp_of_tendsto_weakSpace hn hp hpn hweak
  exact tendsto_radialEigval_of_weak hn hR hp hpn m hbd hw

/-- Weak-to-strong `H¹_{w,R}(0, R)` sequential continuity of `radialEigFun` wrt
`WeakSpace ℝ (Lp ℝ p (radialMeasure n R))`. -/
theorem tendsto_radialEigFun_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q)) →
    Tendsto (fun k ↦ radialEigFun hn hR hp hpn (q_seq k) m) atTop
      (𝓝 (radialEigFun hn hR hp hpn q m)) := by
  intro _ hweak; obtain ⟨_, hbd, hw⟩ := weak_hyp_of_tendsto_weakSpace hn hp hpn hweak
  exact tendsto_radialEigFun_of_weak hn hR hp hpn m hbd hw

/-- Weak-to-strong `L²_w(0, R)` sequential continuity of `radialValL ∘ radialEigFun` wrt
`WeakSpace ℝ (Lp ℝ p (radialMeasure n R))`. -/
theorem tendsto_radialValL_radialEigFun_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q)) →
    Tendsto (fun k ↦ radialValL n R (by omega) (radialEigFun hn hR hp hpn (q_seq k) m)) atTop
      (𝓝 (radialValL n R (by omega) (radialEigFun hn hR hp hpn q m))) := by
  intro _ hweak; obtain ⟨_, hbd, hw⟩ := weak_hyp_of_tendsto_weakSpace hn hp hpn hweak
  exact tendsto_radialValL_radialEigFun_of_weak hn hR hp hpn m hbd hw

/-- Weak sequential continuity of `nodalRadius` wrt `WeakSpace ℝ (Lp ℝ p (radialMeasure n R))`. -/
theorem tendsto_nodalRadius_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (j : Fin (m - 1))
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q)) →
    Tendsto (fun k ↦ nodalRadius hn hR hp hpn (q_seq k) m j) atTop
      (𝓝 (nodalRadius hn hR hp hpn q m j)) := by
  intro _ hweak; obtain ⟨_, hbd, hw⟩ := weak_hyp_of_tendsto_weakSpace hn hp hpn hweak
  exact tendsto_nodalRadius_of_weak hn hR hp hpn m j hbd hw

/-- Weak sequential continuity of `nodalVec` wrt `WeakSpace ℝ (Lp ℝ p (radialMeasure n R))`. -/
theorem tendsto_nodalVec_of_tendsto_weakSpace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n R)) q)) →
    Tendsto (fun k ↦ nodalVec hn hR hp hpn (q_seq k) m) atTop
      (𝓝 (nodalVec hn hR hp hpn q m)) := by
  intro _ hweak; obtain ⟨_, hbd, hw⟩ := weak_hyp_of_tendsto_weakSpace hn hp hpn hweak
  exact tendsto_nodalVec_of_weak hn hR hp hpn m hbd hw

/-- Strong `Lᵖ_w(0, R)` continuity of the `m`-th Dirichlet eigenvalue `radialEigval`. -/
theorem continuous_radialEigval {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Continuous (fun q : Lp ℝ p (radialMeasure n R) ↦ radialEigval hn hR hp hpn q m) := by
  intro _; rw [continuous_iff_seqContinuous]; intro _ q hq
  exact tendsto_radialEigval_of_tendsto_weakSpace hn hR hp hpn m
    (((toWeakSpaceCLM ℝ (Lp ℝ p (radialMeasure n R))).continuous.tendsto q).comp hq)

/-- Strong `Lᵖ_w(0, R)`-to-`H¹_{w,R}(0, R)` continuity of `radialEigFun`. -/
theorem continuous_radialEigFun {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Continuous (fun q : Lp ℝ p (radialMeasure n R) ↦ radialEigFun hn hR hp hpn q m) := by
  intro _; rw [continuous_iff_seqContinuous]; intro _ q hq
  exact tendsto_radialEigFun_of_tendsto_weakSpace hn hR hp hpn m
    (((toWeakSpaceCLM ℝ (Lp ℝ p (radialMeasure n R))).continuous.tendsto q).comp hq)

/-- Strong `Lᵖ_w(0, R)` continuity of each interior nodal radius `nodalRadius`. -/
theorem continuous_nodalRadius {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (j : Fin (m - 1)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Continuous (fun q : Lp ℝ p (radialMeasure n R) ↦ nodalRadius hn hR hp hpn q m j) := by
  intro _; rw [continuous_iff_seqContinuous]; intro _ q hq
  exact tendsto_nodalRadius_of_tendsto_weakSpace hn hR hp hpn m j
    (((toWeakSpaceCLM ℝ (Lp ℝ p (radialMeasure n R))).continuous.tendsto q).comp hq)

/-- Strong `Lᵖ_w(0, R)` continuity of the ordered interior nodal vector `nodalVec`. -/
theorem continuous_nodalVec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Continuous (fun q : Lp ℝ p (radialMeasure n R) ↦ nodalVec hn hR hp hpn q m) := by
  intro _; rw [continuous_iff_seqContinuous]; intro _ q hq
  exact tendsto_nodalVec_of_tendsto_weakSpace hn hR hp hpn m
    (((toWeakSpaceCLM ℝ (Lp ℝ p (radialMeasure n R))).continuous.tendsto q).comp hq)

/-- Preimages of closed sets under `q ↦ nodalVec q m` are sequentially weakly closed in
`Lᵖ_w(0, R)`. -/
theorem isWeakSeqClosed_nodalVec_preimage {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) {K : Set (Fin (m - 1) → ℝ)}
    (hK : IsClosed K) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    TauCeti.IsWeakSeqClosed
      ((fun q : Lp ℝ p (radialMeasure n R) ↦ nodalVec hn hR hp hpn q m) ⁻¹' K) := by
  intro _; rw [TauCeti.isWeakSeqClosed_iff]; intro _ _ hq_mem hweak
  exact hK.mem_of_tendsto (tendsto_nodalVec_of_tendsto_weakSpace hn hR hp hpn m hweak)
    (Eventually.of_forall hq_mem)

/-- Preimages of closed sets under `q ↦ nodalRadius q m j` are sequentially weakly closed in
`Lᵖ_w(0, R)`. -/
theorem isWeakSeqClosed_nodalRadius_preimage {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ) (j : Fin (m - 1))
    {K : Set ℝ} (hK : IsClosed K) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    TauCeti.IsWeakSeqClosed
      ((fun q : Lp ℝ p (radialMeasure n R) ↦ nodalRadius hn hR hp hpn q m j) ⁻¹' K) := by
  intro _; rw [TauCeti.isWeakSeqClosed_iff]; intro _ _ hq_mem hweak
  exact hK.mem_of_tendsto (tendsto_nodalRadius_of_tendsto_weakSpace hn hR hp hpn m j hweak)
    (Eventually.of_forall hq_mem)

end Papers.arxiv_2609_16481

end
