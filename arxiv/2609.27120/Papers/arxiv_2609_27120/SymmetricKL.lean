module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27120.Operator

import Papers.arxiv_2609_27120.MaxEntFamily
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Symmetric Kullback–Leibler Selection and Ordering Invariance

This module formalizes the decision-theoretic variational characterization of the normalized
geometric mean as the unique minimizer of the boundary-symmetric Kullback–Leibler objective,
bridges the finite discrete KL objective to `InformationTheory.klDiv`, establishes ordering and
$\arg\max$ invariance across the positive-exponent exponential family $W^*_\lambda$, and records the
exact coincidence criterion and separation witness between the geometric mean and the unit-exponent
DBCI operator.

## Main declarations

- `Papers.arxiv_2609_27120.symKLObjective`: the boundary-symmetric KL objective
  $D_{\mathrm{sym}}(p') = \tfrac{1}{2}\bigl(D_{\mathrm{KL}}(p' \Vert p_{\mathrm{fwd}}) +
  D_{\mathrm{KL}}(p' \Vert p_{\mathrm{bwd}})\bigr)$.
- `Papers.arxiv_2609_27120.toReal_klDiv_toPMF_eq_discreteKLDiv`,
  `Papers.arxiv_2609_27120.symKLObjective_eq_half_klDiv`: exact agreement between
  `InformationTheory.discreteKLDiv` / `symKLObjective` and `InformationTheory.klDiv`.
- `Papers.arxiv_2609_27120.geoMeanDist`: normalized geometric mean
  $p'_{\mathrm{geo}}(x) = \mathcal{C}[\sqrt{p_{\mathrm{fwd}}\,p_{\mathrm{bwd}}}](x)$, with
  `Papers.arxiv_2609_27120.geoMeanDist_eq_expFamilyWeight` identifying it with
  $W^*_{1/2}$.
- `Papers.arxiv_2609_27120.symKLObjective_eq_discreteKLDiv_sub_log`,
  `Papers.arxiv_2609_27120.symKLObjective_geoMeanDist_le`,
  `Papers.arxiv_2609_27120.symKLObjective_eq_min_iff`,
  `Papers.arxiv_2609_27120.existsUnique_symKLObjective_minimizer`: global minimization and
  uniqueness of `geoMeanDist` over the probability simplex.
- `Papers.arxiv_2609_27120.argmaxSet`,
  `Papers.arxiv_2609_27120.expFamilyWeight_le_iff_mul_le`,
  `Papers.arxiv_2609_27120.expFamilyWeight_lt_iff_mul_lt`,
  `Papers.arxiv_2609_27120.argmaxSet_expFamilyWeight_eq`,
  `Papers.arxiv_2609_27120.argmaxSet_dbciOperator_eq_geoMeanDist`: ordering and maximizer-set
  invariance across $\lambda > 0$.
- `Papers.arxiv_2609_27120.geoMeanDist_eq_dbciOperator_iff`,
  `Papers.arxiv_2609_27120.exists_geoMeanDist_ne_dbciOperator`: exact coincidence condition
  and separation witness on `Fin 2`.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`):
- Section 5: `symKLObjective`, `symKLObjective_def`,
  `symKLObjective_apply`, `symKLObjective_comm`, `symKLObjective_eq_sum`,
  `klDiv_toPMF_eq_ofReal_discreteKLDiv`, `toReal_klDiv_toPMF_eq_discreteKLDiv`,
  `symKLObjective_eq_half_klDiv`.
- Lemma 12 and Appendix A proof:
  `geoMeanDist`, `geoMeanDist_def`, `geoMeanDist_apply`, `geoMeanDist_comm`,
  `geoMeanDist_eq_expFamilyWeight`, `geoMeanDist_pos`, `isProbDist_geoMeanDist`,
  `symKLObjective_eq_discreteKLDiv_sub_log`, `symKLObjective_geoMeanDist_eq`,
  `symKLObjective_geoMeanDist_le`, `symKLObjective_eq_min_iff`,
  `existsUnique_symKLObjective_minimizer`.
- Proposition 13 and Appendix A proof:
  `expFamilyWeight_le_iff_mul_le`, `expFamilyWeight_lt_iff_mul_lt`, `argmaxSet`, `argmaxSet_def`,
  `mem_argmaxSet_iff`, `argmaxSet_expFamilyWeight_eq`, `dbciOperator_le_iff_geoMeanDist_le`,
  `argmaxSet_dbciOperator_eq_geoMeanDist`.
- Remark 14: `geoMeanDist_eq_dbciOperator_iff`,
  `exists_geoMeanDist_ne_dbciOperator`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators

section SymmetricKLObjective

variable {X : Type*}

/-- The boundary-symmetric Kullback–Leibler objective
$D_{\mathrm{sym}}(p') = \tfrac{1}{2}\bigl(D_{\mathrm{KL}}(p' \Vert p_{\mathrm{fwd}}) +
D_{\mathrm{KL}}(p' \Vert p_{\mathrm{bwd}})\bigr)$ on a finite outcome space `X`. -/
@[expose]
def symKLObjective [Fintype X] (pfwd pbwd p' : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (InformationTheory.discreteKLDiv p' pfwd + InformationTheory.discreteKLDiv p' pbwd)

/-- Definitional unfolding of `symKLObjective`. -/
lemma symKLObjective_def [Fintype X] (pfwd pbwd : X → ℝ) :
    symKLObjective pfwd pbwd = fun p' ↦
      (1 / 2 : ℝ) * (InformationTheory.discreteKLDiv p' pfwd +
        InformationTheory.discreteKLDiv p' pbwd) :=
  rfl

/-- Pointwise evaluation of `symKLObjective`. -/
@[simp, grind =]
lemma symKLObjective_apply [Fintype X] (pfwd pbwd p' : X → ℝ) :
    symKLObjective pfwd pbwd p' =
      (1 / 2 : ℝ) * (InformationTheory.discreteKLDiv p' pfwd +
        InformationTheory.discreteKLDiv p' pbwd) :=
  rfl

/-- `symKLObjective` is symmetric under exchanging the forward and backward boundary weights. -/
lemma symKLObjective_comm [Fintype X] (pfwd pbwd p' : X → ℝ) :
    symKLObjective pfwd pbwd p' = symKLObjective pbwd pfwd p' := by
  rw [symKLObjective_apply, symKLObjective_apply, add_comm]

/-- Sum expansion of `symKLObjective` matching the pointwise log-ratio expression. -/
theorem symKLObjective_eq_sum [Fintype X] (pfwd pbwd p' : X → ℝ) :
    symKLObjective pfwd pbwd p' =
      (1 / 2 : ℝ) * ∑ x : X, p' x * (Real.log (p' x / pfwd x) + Real.log (p' x / pbwd x)) := by
  rw [symKLObjective_apply, InformationTheory.discreteKLDiv_eq_sum,
    InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Bridge between `InformationTheory.klDiv` on induced finite measures and
`InformationTheory.discreteKLDiv` when the reference distribution is strictly positive. -/
theorem klDiv_toPMF_eq_ofReal_discreteKLDiv [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure =
      ENNReal.ofReal (InformationTheory.discreteKLDiv p q) := by
  have hν : ∀ x : X, hq.toPMF.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [hq.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x), hq.toPMF_apply]
    simp [hq_pos x]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
  congr 1
  have hterm : ∀ x : X,
      hp.toPMF.toMeasure.real {x} *
          Real.log (hp.toPMF.toMeasure.real {x} / hq.toPMF.toMeasure.real {x}) =
        p x * Real.log (p x / q x) := fun x ↦ by
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real,
      hp.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
      hq.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
      hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]
  simp_rw [hterm, MeasureTheory.probReal_univ, ← InformationTheory.discreteKLDiv_eq_sum]
  ring

/-- Real-valued agreement between
`(InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal` and
`InformationTheory.discreteKLDiv p q` for strictly positive reference distributions. -/
theorem toReal_klDiv_toPMF_eq_discreteKLDiv [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    (InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal =
      InformationTheory.discreteKLDiv p q := by
  rw [klDiv_toPMF_eq_ofReal_discreteKLDiv hp hq hq_pos, ENNReal.toReal_ofReal]
  exact InformationTheory.discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one
    fun x hqx ↦ absurd hqx (hq_pos x).ne'

/-- Agreement between `symKLObjective` and the half-sum of real-valued `InformationTheory.klDiv`
divergences on strictly positive boundary distributions. -/
theorem symKLObjective_eq_half_klDiv [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {pfwd pbwd p' : X → ℝ} (hfwd : IsProbDist pfwd) (hbwd : IsProbDist pbwd)
    (hp' : IsProbDist p') (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    symKLObjective pfwd pbwd p' =
      (1 / 2 : ℝ) *
        ((InformationTheory.klDiv hp'.toPMF.toMeasure hfwd.toPMF.toMeasure).toReal +
          (InformationTheory.klDiv hp'.toPMF.toMeasure hbwd.toPMF.toMeasure).toReal) := by
  rw [symKLObjective_apply, toReal_klDiv_toPMF_eq_discreteKLDiv hp' hfwd hfwd_pos,
    toReal_klDiv_toPMF_eq_discreteKLDiv hp' hbwd hbwd_pos]

end SymmetricKLObjective

section GeometricMeanMinimizer

variable {X : Type*}

/-- Normalized geometric-mean distribution
$p'_{\mathrm{geo}}(x) = \frac{\sqrt{p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x)}}
{\sum_{y \in X} \sqrt{p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)}}$ on a finite outcome space `X`. -/
@[expose]
def geoMeanDist [Fintype X] (pfwd pbwd : X → ℝ) : X → ℝ :=
  normalizeWeight (fun x ↦ Real.sqrt (pfwd x * pbwd x))

/-- Definitional unfolding of `geoMeanDist`. -/
lemma geoMeanDist_def [Fintype X] (pfwd pbwd : X → ℝ) :
    geoMeanDist pfwd pbwd = normalizeWeight (fun x ↦ Real.sqrt (pfwd x * pbwd x)) :=
  rfl

/-- Pointwise evaluation of `geoMeanDist`. -/
@[simp, grind =]
lemma geoMeanDist_apply [Fintype X] (pfwd pbwd : X → ℝ) (x : X) :
    geoMeanDist pfwd pbwd x =
      Real.sqrt (pfwd x * pbwd x) / ∑ y : X, Real.sqrt (pfwd y * pbwd y) := by
  rw [geoMeanDist_def, normalizeWeight_apply]

/-- `geoMeanDist` is symmetric under exchange of the forward and backward boundary weights. -/
lemma geoMeanDist_comm [Fintype X] (pfwd pbwd : X → ℝ) :
    geoMeanDist pfwd pbwd = geoMeanDist pbwd pfwd := by
  simp only [geoMeanDist_def, mul_comm]

/-- Identification of `geoMeanDist pfwd pbwd` with the half-exponent family member
`expFamilyWeight pfwd pbwd (1 / 2)`. -/
theorem geoMeanDist_eq_expFamilyWeight [Fintype X] (pfwd pbwd : X → ℝ) :
    geoMeanDist pfwd pbwd = expFamilyWeight pfwd pbwd (1 / 2) := by
  ext x
  rw [geoMeanDist_apply, expFamilyWeight_apply]
  simp_rw [Real.sqrt_eq_rpow]

/-- On strictly positive boundary weights over a finite nonempty space, `geoMeanDist` is strictly
positive everywhere. -/
lemma geoMeanDist_pos [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (x : X) :
    0 < geoMeanDist pfwd pbwd x :=
  normalizeWeight_pos (fun y ↦ Real.sqrt_pos.mpr (mul_pos (hfwd_pos y) (hbwd_pos y))) x

/-- On strictly positive boundary weights over a finite nonempty space, `geoMeanDist` is a
probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_geoMeanDist [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    IsProbDist (geoMeanDist pfwd pbwd) :=
  isProbDist_normalizeWeight
    (fun y ↦ Real.sqrt_nonneg (pfwd y * pbwd y))
    (Finset.sum_pos (fun y _ ↦ Real.sqrt_pos.mpr (mul_pos (hfwd_pos y) (hbwd_pos y)))
      Finset.univ_nonempty)

/-- Divergence decomposition of the symmetric KL objective relative to `geoMeanDist`:
$D_{\mathrm{sym}}(p') = D_{\mathrm{KL}}(p' \Vert p'_{\mathrm{geo}}) -
\log \sum_y \sqrt{p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)}$. -/
theorem symKLObjective_eq_discreteKLDiv_sub_log [Fintype X] {pfwd pbwd p' : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (hp' : IsProbDist p') :
    symKLObjective pfwd pbwd p' =
      InformationTheory.discreteKLDiv p' (geoMeanDist pfwd pbwd) -
        Real.log (∑ y : X, Real.sqrt (pfwd y * pbwd y)) := by
  have hne : Nonempty X := hp'.nonempty
  set C : ℝ := ∑ y : X, Real.sqrt (pfwd y * pbwd y)
  have hC : 0 < C :=
    Finset.sum_pos (fun y _ ↦ Real.sqrt_pos.mpr (mul_pos (hfwd_pos y) (hbwd_pos y)))
      Finset.univ_nonempty
  have hterm : ∀ x : X,
      (1 / 2 : ℝ) * (p' x * (Real.log (p' x / pfwd x) + Real.log (p' x / pbwd x))) =
        p' x * Real.log (p' x / geoMeanDist pfwd pbwd x) - p' x * Real.log C := fun x ↦ by
    by_cases hpx : p' x = 0
    · simp [hpx]
    · have hpx_pos : 0 < p' x := lt_of_le_of_ne (hp'.nonneg x) (Ne.symm hpx)
      have hs_pos : 0 < Real.sqrt (pfwd x * pbwd x) :=
        Real.sqrt_pos.mpr (mul_pos (hfwd_pos x) (hbwd_pos x))
      have hdiv_geo : p' x / geoMeanDist pfwd pbwd x =
          (p' x / Real.sqrt (pfwd x * pbwd x)) * C := by
        rw [geoMeanDist_apply]
        change p' x / (Real.sqrt (pfwd x * pbwd x) / C) = _
        field_simp [hs_pos.ne', hC.ne']
      have hlog_sqrt : Real.log (Real.sqrt (pfwd x * pbwd x)) =
          (1 / 2 : ℝ) * (Real.log (pfwd x) + Real.log (pbwd x)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos (hfwd_pos x) (hbwd_pos x)),
          Real.log_mul (hfwd_pos x).ne' (hbwd_pos x).ne']
      rw [hdiv_geo, Real.log_mul (div_pos hpx_pos hs_pos).ne' hC.ne',
        Real.log_div hpx_pos.ne' hs_pos.ne', hlog_sqrt,
        Real.log_div hpx_pos.ne' (hfwd_pos x).ne', Real.log_div hpx_pos.ne' (hbwd_pos x).ne']
      ring
  rw [symKLObjective_eq_sum, Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ hterm x,
    Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_mul,
    hp'.sum_eq_one, one_mul]

/-- Value of the symmetric KL objective at the normalized geometric mean:
$D_{\mathrm{sym}}(p'_{\mathrm{geo}}) =
-\log \sum_y \sqrt{p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)}$. -/
theorem symKLObjective_geoMeanDist_eq [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    symKLObjective pfwd pbwd (geoMeanDist pfwd pbwd) =
      -Real.log (∑ y : X, Real.sqrt (pfwd y * pbwd y)) := by
  rw [symKLObjective_eq_discreteKLDiv_sub_log hfwd_pos hbwd_pos
      (isProbDist_geoMeanDist hfwd_pos hbwd_pos),
    InformationTheory.discreteKLDiv_self, zero_sub]

/-- Global optimality of `geoMeanDist`: for strictly positive boundary weights on a finite
space, `geoMeanDist pfwd pbwd` minimizes `symKLObjective pfwd pbwd` over every probability
distribution `p'`. -/
theorem symKLObjective_geoMeanDist_le [Fintype X] {pfwd pbwd p' : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (hp' : IsProbDist p') :
    symKLObjective pfwd pbwd (geoMeanDist pfwd pbwd) ≤ symKLObjective pfwd pbwd p' := by
  have hne : Nonempty X := hp'.nonempty
  have hgeo := isProbDist_geoMeanDist hfwd_pos hbwd_pos
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p' (geoMeanDist pfwd pbwd) :=
    InformationTheory.discreteKLDiv_nonneg hp'.nonneg hgeo.nonneg hp'.sum_eq_one hgeo.sum_eq_one
      fun x hx ↦ absurd hx (geoMeanDist_pos hfwd_pos hbwd_pos x).ne'
  rw [symKLObjective_geoMeanDist_eq hfwd_pos hbwd_pos,
    symKLObjective_eq_discreteKLDiv_sub_log hfwd_pos hbwd_pos hp']
  linarith

/-- Equality characterization for the symmetric KL minimum: a probability distribution `p'` attains
the minimum value `symKLObjective pfwd pbwd (geoMeanDist pfwd pbwd)` if and only if
`p' = geoMeanDist pfwd pbwd`. -/
theorem symKLObjective_eq_min_iff [Fintype X] {pfwd pbwd p' : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (hp' : IsProbDist p') :
    symKLObjective pfwd pbwd p' = symKLObjective pfwd pbwd (geoMeanDist pfwd pbwd) ↔
      p' = geoMeanDist pfwd pbwd := by
  have hne : Nonempty X := hp'.nonempty
  rw [symKLObjective_eq_discreteKLDiv_sub_log hfwd_pos hbwd_pos hp',
    symKLObjective_geoMeanDist_eq hfwd_pos hbwd_pos, sub_eq_iff_eq_add, neg_add_cancel,
    discreteKLDiv_eq_zero_iff_of_pos hp'
      (isProbDist_geoMeanDist hfwd_pos hbwd_pos) (geoMeanDist_pos hfwd_pos hbwd_pos)]

/-- Unique global minimizer over the probability simplex: `geoMeanDist pfwd pbwd` is the unique
probability distribution minimizing `symKLObjective pfwd pbwd`. -/
theorem existsUnique_symKLObjective_minimizer [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    ∃! p', IsProbDist p' ∧
      ∀ q', IsProbDist q' → symKLObjective pfwd pbwd p' ≤ symKLObjective pfwd pbwd q' := by
  refine ⟨geoMeanDist pfwd pbwd,
    ⟨isProbDist_geoMeanDist hfwd_pos hbwd_pos, fun q' hq' ↦
      symKLObjective_geoMeanDist_le hfwd_pos hbwd_pos hq'⟩,
    fun p' ⟨hp', hmin⟩ ↦ ?_⟩
  exact (symKLObjective_eq_min_iff hfwd_pos hbwd_pos hp').mp
    (le_antisymm (hmin _ (isProbDist_geoMeanDist hfwd_pos hbwd_pos))
      (symKLObjective_geoMeanDist_le hfwd_pos hbwd_pos hp'))

end GeometricMeanMinimizer

section OrderingInvariance

variable {X : Type*}

/-- Non-strict ordering invariance along the equal-exponent family: for `0 < lam` and strictly
positive boundary weights on a finite nonempty space, `expFamilyWeight pfwd pbwd lam` orders
outcomes identically to `fun x ↦ pfwd x * pbwd x`. -/
theorem expFamilyWeight_le_iff_mul_le [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (x y : X) :
    expFamilyWeight pfwd pbwd lam x ≤ expFamilyWeight pfwd pbwd lam y ↔
      pfwd x * pbwd x ≤ pfwd y * pbwd y := by
  have hZ : 0 < ∑ z : X, (pfwd z * pbwd z) ^ lam :=
    Finset.sum_pos (fun z _ ↦ Real.rpow_pos_of_pos (mul_pos (hfwd_pos z) (hbwd_pos z)) lam)
      Finset.univ_nonempty
  rw [expFamilyWeight_apply, expFamilyWeight_apply, div_le_div_iff_of_pos_right hZ,
    Real.rpow_le_rpow_iff (mul_pos (hfwd_pos x) (hbwd_pos x)).le
      (mul_pos (hfwd_pos y) (hbwd_pos y)).le hlam]

/-- Strict ordering invariance along the equal-exponent family: for `0 < lam` and strictly positive
boundary weights on a finite nonempty space, strict inequalities under
`expFamilyWeight pfwd pbwd lam` agree with those under `fun x ↦ pfwd x * pbwd x`. -/
theorem expFamilyWeight_lt_iff_mul_lt [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (x y : X) :
    expFamilyWeight pfwd pbwd lam x < expFamilyWeight pfwd pbwd lam y ↔
      pfwd x * pbwd x < pfwd y * pbwd y := by
  have hZ : 0 < ∑ z : X, (pfwd z * pbwd z) ^ lam :=
    Finset.sum_pos (fun z _ ↦ Real.rpow_pos_of_pos (mul_pos (hfwd_pos z) (hbwd_pos z)) lam)
      Finset.univ_nonempty
  rw [expFamilyWeight_apply, expFamilyWeight_apply, div_lt_div_iff_of_pos_right hZ,
    Real.rpow_lt_rpow_iff (mul_pos (hfwd_pos x) (hbwd_pos x)).le
      (mul_pos (hfwd_pos y) (hbwd_pos y)).le hlam]

/-- The set of global maximizers $\arg\max_{x \in X} p(x) = \{x \mid \forall y,\, p(y) \le p(x)\}$
of a real-valued weight function `p : X → ℝ`. -/
@[expose]
def argmaxSet (p : X → ℝ) : Set X :=
  {x | ∀ y, p y ≤ p x}

/-- Definitional unfolding of `argmaxSet`. -/
lemma argmaxSet_def (p : X → ℝ) :
    argmaxSet p = {x | ∀ y, p y ≤ p x} :=
  rfl

/-- Membership characterization of `argmaxSet`. -/
@[grind =]
lemma mem_argmaxSet_iff (p : X → ℝ) (x : X) :
    x ∈ argmaxSet p ↔ ∀ y, p y ≤ p x :=
  Iff.rfl

/-- Every positive-exponent member `expFamilyWeight pfwd pbwd lam` (`0 < lam`) has the same
maximizer set as the pointwise product `fun x ↦ pfwd x * pbwd x`. -/
theorem argmaxSet_expFamilyWeight_eq [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    argmaxSet (expFamilyWeight pfwd pbwd lam) = argmaxSet (fun x ↦ pfwd x * pbwd x) := by
  ext x
  simp only [mem_argmaxSet_iff, expFamilyWeight_le_iff_mul_le hlam hfwd_pos hbwd_pos]

/-- On strictly positive boundary weights over a finite nonempty space, `dbciOperator pfwd pbwd`
and `geoMeanDist pfwd pbwd` induce the exact same pairwise outcome ordering. -/
theorem dbciOperator_le_iff_geoMeanDist_le [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) (x y : X) :
    dbciOperator pfwd pbwd x ≤ dbciOperator pfwd pbwd y ↔
      geoMeanDist pfwd pbwd x ≤ geoMeanDist pfwd pbwd y := by
  rw [← expFamilyWeight_one pfwd pbwd, geoMeanDist_eq_expFamilyWeight pfwd pbwd,
    expFamilyWeight_le_iff_mul_le one_pos hfwd_pos hbwd_pos,
    expFamilyWeight_le_iff_mul_le (by norm_num) hfwd_pos hbwd_pos]

/-- On strictly positive boundary weights over a finite nonempty space, the unit-exponent DBCI
operator and the normalized geometric mean share the exact same maximizer set. -/
theorem argmaxSet_dbciOperator_eq_geoMeanDist [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    argmaxSet (dbciOperator pfwd pbwd) = argmaxSet (geoMeanDist pfwd pbwd) := by
  rw [← expFamilyWeight_one pfwd pbwd, geoMeanDist_eq_expFamilyWeight pfwd pbwd,
    argmaxSet_expFamilyWeight_eq one_pos hfwd_pos hbwd_pos,
    argmaxSet_expFamilyWeight_eq (by norm_num) hfwd_pos hbwd_pos]

end OrderingInvariance

section DecisionVsDistribution

variable {X : Type*}

/-- On strictly positive boundary weights over a finite nonempty space, `geoMeanDist pfwd pbwd`
coincides with `dbciOperator pfwd pbwd` if and only if the pointwise product `pfwd x * pbwd x` is
constant across `X`. -/
theorem geoMeanDist_eq_dbciOperator_iff [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd_pos : ∀ x, 0 < pfwd x) (hbwd_pos : ∀ x, 0 < pbwd x) :
    geoMeanDist pfwd pbwd = dbciOperator pfwd pbwd ↔
      ∀ x y, pfwd x * pbwd x = pfwd y * pbwd y := by
  have hs_pos : ∀ x, 0 < Real.sqrt (pfwd x * pbwd x) :=
    fun x ↦ Real.sqrt_pos.mpr (mul_pos (hfwd_pos x) (hbwd_pos x))
  have hsum_s : 0 < ∑ y : X, Real.sqrt (pfwd y * pbwd y) :=
    Finset.sum_pos (fun y _ ↦ hs_pos y) Finset.univ_nonempty
  have hsum_w : 0 < ∑ y : X, pfwd y * pbwd y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hfwd_pos y) (hbwd_pos y)) Finset.univ_nonempty
  rw [geoMeanDist_def, dbciOperator_eq_normalizeWeight,
    normalizeWeight_eq_iff_proportional hsum_s hsum_w]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, hprop⟩ x y
    have hinv : ∀ z : X, Real.sqrt (pfwd z * pbwd z) = c⁻¹ := fun z ↦ by
      set s : ℝ := Real.sqrt (pfwd z * pbwd z)
      have hs : 0 < s := hs_pos z
      have hz : 1 * s = (c * s) * s := by
        calc
          1 * s = s := one_mul s
          _ = c * (pfwd z * pbwd z) := hprop z
          _ = c * (s * s) := by
            rw [Real.mul_self_sqrt (mul_pos (hfwd_pos z) (hbwd_pos z)).le]
          _ = (c * s) * s := (mul_assoc c s s).symm
      exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hs.ne' hz).symm
    have hxy : Real.sqrt (pfwd x * pbwd x) = Real.sqrt (pfwd y * pbwd y) := by
      rw [hinv x, hinv y]
    calc
      pfwd x * pbwd x = Real.sqrt (pfwd x * pbwd x) * Real.sqrt (pfwd x * pbwd x) :=
        (Real.mul_self_sqrt (mul_pos (hfwd_pos x) (hbwd_pos x)).le).symm
      _ = Real.sqrt (pfwd y * pbwd y) * Real.sqrt (pfwd y * pbwd y) := by rw [hxy]
      _ = pfwd y * pbwd y := Real.mul_self_sqrt (mul_pos (hfwd_pos y) (hbwd_pos y)).le
  · intro hconst
    obtain ⟨x₀⟩ := ‹Nonempty X›
    set s₀ : ℝ := Real.sqrt (pfwd x₀ * pbwd x₀)
    have hs₀ : 0 < s₀ := hs_pos x₀
    refine ⟨s₀⁻¹, inv_pos.mpr hs₀, fun x ↦ ?_⟩
    calc
      Real.sqrt (pfwd x * pbwd x) = s₀ := by rw [hconst x x₀]
      _ = s₀⁻¹ * (s₀ * s₀) := by rw [← mul_assoc, inv_mul_cancel₀ hs₀.ne', one_mul]
      _ = s₀⁻¹ * (pfwd x₀ * pbwd x₀) := by
        rw [Real.mul_self_sqrt (mul_pos (hfwd_pos x₀) (hbwd_pos x₀)).le]
      _ = s₀⁻¹ * (pfwd x * pbwd x) := by rw [hconst x x₀]

/-- Separation witness on `Fin 2`: there exist strictly positive probability distributions `pfwd`
and `pbwd` whose normalized geometric mean and DBCI operator differ as distributions while sharing
the exact same maximizer set. -/
theorem exists_geoMeanDist_ne_dbciOperator :
    ∃ (pfwd pbwd : Fin 2 → ℝ),
      IsProbDist pfwd ∧ IsProbDist pbwd ∧
        (∀ x, 0 < pfwd x) ∧ (∀ x, 0 < pbwd x) ∧
        geoMeanDist pfwd pbwd ≠ dbciOperator pfwd pbwd ∧
        argmaxSet (dbciOperator pfwd pbwd) = argmaxSet (geoMeanDist pfwd pbwd) := by
  let pfwd : Fin 2 → ℝ := binaryPrior (1 / 5)
  let pbwd : Fin 2 → ℝ := binaryPrior (121 / 125)
  have hfwd_pos : ∀ x, 0 < pfwd x := fun x ↦ by fin_cases x <;> norm_num [pfwd]
  have hbwd_pos : ∀ x, 0 < pbwd x := fun x ↦ by fin_cases x <;> norm_num [pbwd]
  refine ⟨pfwd, pbwd, isProbDist_binaryPrior (by norm_num) (by norm_num),
    isProbDist_binaryPrior (by norm_num) (by norm_num), hfwd_pos, hbwd_pos, fun h ↦ ?_,
    argmaxSet_dbciOperator_eq_geoMeanDist hfwd_pos hbwd_pos⟩
  have h0 := congr_fun h 0
  simp only [geoMeanDist_apply, dbciOperator_apply, Fin.sum_univ_two, pfwd, pbwd,
    binaryPrior_zero, binaryPrior_one] at h0
  rw [show (1 / 5 : ℝ) * (121 / 125) = (11 / 25) ^ 2 by norm_num,
    show (1 - (1 / 5 : ℝ)) * (1 - 121 / 125) = (4 / 25) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at h0
  norm_num at h0

end DecisionVsDistribution

end Papers.arxiv_2609_27120
