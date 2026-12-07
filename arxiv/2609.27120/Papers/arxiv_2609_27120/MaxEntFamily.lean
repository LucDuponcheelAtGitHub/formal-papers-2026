module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27120.Operator

/-!
# Maximum-Entropy Family of Two-Boundary Combinations

This module formalizes the variational characterization of the equal-exponent two-boundary family
over a finite outcome space $X$ under a prescribed moment constraint on the joint log-overlap
statistic $g(x) = \log p_{\mathrm{fwd}}(x) + \log p_{\mathrm{bwd}}(x)$, establishing strict
monotonicity and bijectivity of the exponential-family moment map onto the interior of the convex
hull of $g(X)$, global uniqueness on the full simplex via an exact Kullback–Leibler identity,
extremal level-set limits as $\lambda \to \pm\infty$, the degenerate constant-$g$ regime,
recovery of `dbciOperator` at $\lambda = 1$, and likelihood-ratio amplification.

## Main declarations

- `Papers.arxiv_2609_27120.logOverlapStat`: joint log-overlap statistic
  $g(x) = \log p_{\mathrm{fwd}}(x) + \log p_{\mathrm{bwd}}(x)$.
- `Papers.arxiv_2609_27120.shannonEntropyDist`: real-valued Shannon entropy
  $H(W) = -\sum_{x \in X} W(x) \log W(x)$, bridged to `InformationTheory.pmfShannonEntropyReal`
  via `shannonEntropyDist_eq_pmfShannonEntropyReal`.
- `Papers.arxiv_2609_27120.expFamilyPartition`,
  `Papers.arxiv_2609_27120.expFamilyMoment`: exponential-family partition function
  $Z(\lambda) = \sum_x e^{\lambda g(x)}$ and expected log-overlap moment $m(\lambda)$.
- `Papers.arxiv_2609_27120.expFamilyWeight_eq_exp_div_partition`: exponential-family form
  $W^*_\lambda(x) = e^{\lambda g(x)} / Z(\lambda)$ on strictly positive boundary weights.
- `Papers.arxiv_2609_27120.discreteKLDiv_eq_zero_iff_of_pos`,
  `Papers.arxiv_2609_27120.shannonEntropyDist_add_discreteKLDiv_eq`: exact KL–entropy
  duality over the full simplex including boundary points.
- `Papers.arxiv_2609_27120.hasDerivAt_expFamilyMoment`,
  `Papers.arxiv_2609_27120.strictMono_expFamilyMoment`,
  `Papers.arxiv_2609_27120.continuous_expFamilyMoment`,
  `Papers.arxiv_2609_27120.tendsto_expFamilyMoment_atTop`,
  `Papers.arxiv_2609_27120.tendsto_expFamilyMoment_atBot`,
  `Papers.arxiv_2609_27120.interior_convexHull_range_eq_Ioo`,
  `Papers.arxiv_2609_27120.bijOn_expFamilyMoment`: moment derivative, limits, and
  bijection from $\mathbb{R}$ onto the interior of the convex hull of $g(X)$.
- `Papers.arxiv_2609_27120.uniformOnLevel`,
  `Papers.arxiv_2609_27120.uniformOnMax`,
  `Papers.arxiv_2609_27120.uniformOnMin`,
  `Papers.arxiv_2609_27120.maxEnt_interior_unique`,
  `Papers.arxiv_2609_27120.maxEnt_extreme_max`,
  `Papers.arxiv_2609_27120.maxEnt_extreme_min`,
  `Papers.arxiv_2609_27120.maxEnt_constant_degenerate`,
  `Papers.arxiv_2609_27120.maxEnt_one_eq_dbciOperator`: complete interior, extremal, and
  degenerate maximum-entropy characterization and unit-exponent recovery of `dbciOperator`.
- `Papers.arxiv_2609_27120.expFamilyWeight_zero_eq_uniform`,
  `Papers.arxiv_2609_27120.expFamilyMoment_zero`,
  `Papers.arxiv_2609_27120.expFamilyWeight_div_lt_div_of_lt`: informational
  interpretation at $\lambda = 0$ and likelihood-ratio amplification for $\lambda_1 < \lambda_2$.
- `Papers.arxiv_2609_27120.exists_maxEnt_fin_three_interior_witness`: concrete non-vacuity
  witness on `Fin 3`.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`):
- Eq. (5): `logOverlapStat`, `logOverlapStat_def`, `logOverlapStat_apply`,
  `logOverlapStat_eq_log_mul`.
- Section 4 and Eq. (6): `shannonEntropyDist`,
  `shannonEntropyDist_eq_pmfShannonEntropyReal`, `expFamilyPartition`, `expFamilyMoment`,
  `expFamilyWeight_eq_exp_div_partition`.
- Appendix A (proof of Theorem 10):
  `discreteKLDiv_eq_zero_iff_of_pos`, `shannonEntropyDist_add_discreteKLDiv_eq`,
  `hasDerivAt_expFamilyMoment`, `strictMono_expFamilyMoment`, `continuous_expFamilyMoment`,
  `tendsto_expFamilyMoment_atTop`, `tendsto_expFamilyMoment_atBot`,
  `interior_convexHull_range_eq_Ioo`, `bijOn_expFamilyMoment`.
- Theorem 10: `uniformOnLevel`, `uniformOnMax`, `uniformOnMin`,
  `maxEnt_interior_unique`, `maxEnt_extreme_max`, `maxEnt_extreme_min`,
  `maxEnt_constant_degenerate`, `maxEnt_one_eq_dbciOperator`.
- Remark 11: `expFamilyWeight_zero_eq_uniform`, `expFamilyMoment_zero`,
  `expFamilyWeight_div_lt_div_of_lt`, `dbciOperator_div_lt_expFamilyWeight_div_of_one_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators

section LogOverlapAndEntropy

variable {X : Type*}

/-- Joint log-overlap statistic $g(x) = \log p_{\mathrm{fwd}}(x) + \log p_{\mathrm{bwd}}(x)$. -/
@[expose]
def logOverlapStat (pfwd pbwd : X → ℝ) (x : X) : ℝ :=
  Real.log (pfwd x) + Real.log (pbwd x)

/-- Definitional unfolding of `logOverlapStat`. -/
lemma logOverlapStat_def (pfwd pbwd : X → ℝ) :
    logOverlapStat pfwd pbwd = fun x ↦ Real.log (pfwd x) + Real.log (pbwd x) :=
  rfl

/-- Pointwise evaluation of `logOverlapStat`. -/
@[simp, grind =]
lemma logOverlapStat_apply (pfwd pbwd : X → ℝ) (x : X) :
    logOverlapStat pfwd pbwd x = Real.log (pfwd x) + Real.log (pbwd x) :=
  rfl

/-- On strictly positive weights at $x$, `logOverlapStat pfwd pbwd x` equals
$\log(p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x))$. -/
lemma logOverlapStat_eq_log_mul {pfwd pbwd : X → ℝ} {x : X}
    (hf : 0 < pfwd x) (hb : 0 < pbwd x) :
    logOverlapStat pfwd pbwd x = Real.log (pfwd x * pbwd x) := by
  rw [logOverlapStat_apply, Real.log_mul hf.ne' hb.ne']

/-- Real-valued discrete Shannon entropy $H(W) = \sum_{x \in X} -W(x) \log W(x)$ of a real
weight vector $W : X \to \mathbb{R}$ on a finite space $X$. -/
@[expose]
def shannonEntropyDist [Fintype X] (W : X → ℝ) : ℝ :=
  ∑ x : X, Real.negMulLog (W x)

/-- Definitional unfolding of `shannonEntropyDist`. -/
lemma shannonEntropyDist_def [Fintype X] (W : X → ℝ) :
    shannonEntropyDist W = ∑ x : X, Real.negMulLog (W x) :=
  rfl

/-- For any finite probability distribution `W : X → ℝ`, `shannonEntropyDist W` coincides with
`InformationTheory.pmfShannonEntropyReal hW.toPMF`. -/
theorem shannonEntropyDist_eq_pmfShannonEntropyReal [Fintype X] {W : X → ℝ} (hW : IsProbDist W) :
    shannonEntropyDist W = InformationTheory.pmfShannonEntropyReal hW.toPMF := by
  rw [shannonEntropyDist_def, InformationTheory.pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hW.toReal_toPMF_apply]

/-- Shannon entropy of any probability distribution on a finite space is nonnegative. -/
theorem shannonEntropyDist_nonneg [Fintype X] {W : X → ℝ} (hW : IsProbDist W) :
    0 ≤ shannonEntropyDist W := by
  rw [shannonEntropyDist_eq_pmfShannonEntropyReal hW]
  exact InformationTheory.pmfShannonEntropyReal_nonneg hW.toPMF

/-- Shannon entropy of any probability distribution on a finite space is bounded above by
$\log |X|$. -/
theorem shannonEntropyDist_le_log_card [Fintype X] {W : X → ℝ} (hW : IsProbDist W) :
    shannonEntropyDist W ≤ Real.log (Fintype.card X) := by
  rw [shannonEntropyDist_eq_pmfShannonEntropyReal hW]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card hW.toPMF

/-- On a finite nonempty space, a probability distribution attains Shannon entropy $\log |X|$ if
and only if it equals `uniformWeight X`. -/
theorem shannonEntropyDist_eq_log_card_iff [Fintype X] [Nonempty X] {W : X → ℝ}
    (hW : IsProbDist W) :
    shannonEntropyDist W = Real.log (Fintype.card X) ↔ W = uniformWeight X := by
  rw [shannonEntropyDist_eq_pmfShannonEntropyReal hW,
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hW.toProbDist_toPMF, h, uniformFintype_toProbDist]
  · ext x
    rw [IsProbDist.toPMF_apply, h, uniformWeight_apply, PMF.uniformFintype_apply,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- Exponential-family partition function $Z(\lambda) = \sum_{x \in X} \exp(\lambda\,g(x))$
associated with `g = logOverlapStat pfwd pbwd`. -/
@[expose]
def expFamilyPartition [Fintype X] (pfwd pbwd : X → ℝ) (lam : ℝ) : ℝ :=
  ∑ x : X, Real.exp (lam * logOverlapStat pfwd pbwd x)

/-- Definitional unfolding of `expFamilyPartition`. -/
lemma expFamilyPartition_def [Fintype X] (pfwd pbwd : X → ℝ) (lam : ℝ) :
    expFamilyPartition pfwd pbwd lam = ∑ x : X, Real.exp (lam * logOverlapStat pfwd pbwd x) :=
  rfl

/-- On a finite nonempty space, `expFamilyPartition pfwd pbwd lam` is strictly positive. -/
lemma expFamilyPartition_pos [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) (lam : ℝ) :
    0 < expFamilyPartition pfwd pbwd lam := by
  rw [expFamilyPartition_def]
  exact Finset.sum_pos (fun x _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Expected log-overlap moment
$m(\lambda) = \sum_{x \in X} W^*_\lambda(x)\,(\log p_{\mathrm{fwd}}(x) + \log p_{\mathrm{bwd}}(x))$
along the exponential family. -/
@[expose]
def expFamilyMoment [Fintype X] (pfwd pbwd : X → ℝ) (lam : ℝ) : ℝ :=
  ∑ x : X, expFamilyWeight pfwd pbwd lam x * logOverlapStat pfwd pbwd x

/-- Definitional unfolding of `expFamilyMoment`. -/
lemma expFamilyMoment_def [Fintype X] (pfwd pbwd : X → ℝ) (lam : ℝ) :
    expFamilyMoment pfwd pbwd lam =
      ∑ x : X, expFamilyWeight pfwd pbwd lam x * logOverlapStat pfwd pbwd x :=
  rfl

end LogOverlapAndEntropy

section ExpFamilyAndKLDuality

variable {X : Type*}

private lemma rpow_mul_eq_exp_logOverlapStat {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) (x : X) :
    (pfwd x * pbwd x) ^ lam = Real.exp (lam * logOverlapStat pfwd pbwd x) := by
  rw [Real.rpow_def_of_pos (mul_pos (hfwd x) (hbwd x)), logOverlapStat_eq_log_mul (hfwd x) (hbwd x),
    mul_comm]

/-- For strictly positive boundary weights, `expFamilyWeight pfwd pbwd lam` equals the normalized
exponential-family density $e^{\lambda g(x)} / Z(\lambda)$. -/
theorem expFamilyWeight_eq_exp_div_partition [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) (x : X) :
    expFamilyWeight pfwd pbwd lam x =
      Real.exp (lam * logOverlapStat pfwd pbwd x) / expFamilyPartition pfwd pbwd lam := by
  rw [expFamilyWeight_apply, expFamilyPartition_def]
  simp_rw [rpow_mul_eq_exp_logOverlapStat hfwd hbwd lam]

/-- For strictly positive boundary weights on a finite nonempty space, `expFamilyWeight` is a
probability distribution for every $\lambda \in \mathbb{R}$. -/
theorem isProbDist_expFamilyWeight_of_pos [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) :
    IsProbDist (expFamilyWeight pfwd pbwd lam) :=
  isProbDist_expFamilyWeight (fun x ↦ (hfwd x).le) (fun x ↦ (hbwd x).le)
    (Finset.sum_pos (fun y _ ↦ Real.rpow_pos_of_pos (mul_pos (hfwd y) (hbwd y)) lam)
      Finset.univ_nonempty)

/-- When `q` is strictly positive everywhere on a finite space, discrete Kullback–Leibler
divergence between probability distributions `p` and `q` vanishes if and only if `p = q`. -/
theorem discreteKLDiv_eq_zero_iff_of_pos [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    InformationTheory.discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ by rw [h, InformationTheory.discreteKLDiv_self]⟩
  let f : X → ℝ := fun x ↦ p x * Real.log (p x / q x) - (p x - q x)
  have hf_nn : ∀ x : X, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    have hle := Real.self_sub_one_le_mul_log (div_nonneg (hp.nonneg x) (hq_pos x).le)
    have hmul := mul_le_mul_of_nonneg_left hle (hq_pos x).le
    have hqne := (hq_pos x).ne'
    have h1 : q x * (p x / q x - 1) = p x - q x := by field_simp
    have h2 : q x * (p x / q x * Real.log (p x / q x)) = p x * Real.log (p x / q x) := by
      field_simp
    linarith
  have hsum_f : ∑ x : X, f x = 0 := by
    simp only [f, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, hkl]
  have hf_zero : ∀ x ∈ (Finset.univ : Finset X), f x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf_nn x).1 hsum_f
  ext x
  by_contra hne
  have hfx := hf_zero x (Finset.mem_univ x)
  dsimp only [f] at hfx
  have hdiv_ne : p x / q x ≠ 1 := by
    intro h1
    apply hne
    rw [div_eq_one_iff_eq (hq_pos x).ne'] at h1
    exact h1
  have hlt := Real.self_sub_one_lt_mul_log (div_nonneg (hp.nonneg x) (hq_pos x).le) hdiv_ne
  have hmul := mul_lt_mul_of_pos_left hlt (hq_pos x)
  have hqne := (hq_pos x).ne'
  have h1 : q x * (p x / q x - 1) = p x - q x := by field_simp
  have h2 : q x * (p x / q x * Real.log (p x / q x)) = p x * Real.log (p x / q x) := by
    field_simp
  linarith

/-- Exact KL–entropy duality identity over the full probability simplex (including boundary points):
for strictly positive `pfwd, pbwd` and any probability distribution `W`,
$H(W) + D_{\mathrm{KL}}(W \Vert W^*_\lambda) = \log Z(\lambda) - \lambda \sum_x W(x) g(x)$. -/
theorem shannonEntropyDist_add_discreteKLDiv_eq [Fintype X] {pfwd pbwd W : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (hW : IsProbDist W) (lam : ℝ) :
    shannonEntropyDist W + InformationTheory.discreteKLDiv W (expFamilyWeight pfwd pbwd lam) =
      Real.log (expFamilyPartition pfwd pbwd lam) -
        lam * ∑ x : X, W x * logOverlapStat pfwd pbwd x := by
  have : Nonempty X := hW.nonempty
  set Z := expFamilyPartition pfwd pbwd lam
  have hZ : 0 < Z := expFamilyPartition_pos pfwd pbwd lam
  rw [shannonEntropyDist_def, InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ x : X,
      Real.negMulLog (W x) + W x * Real.log (W x / expFamilyWeight pfwd pbwd lam x) =
        W x * Real.log Z - lam * (W x * logOverlapStat pfwd pbwd x) := fun x ↦ by
    by_cases hWx : W x = 0
    · simp [hWx]
    · have hqx : 0 < expFamilyWeight pfwd pbwd lam x := expFamilyWeight_pos hfwd hbwd lam x
      rw [Real.negMulLog, Real.log_div hWx hqx.ne',
        expFamilyWeight_eq_exp_div_partition hfwd hbwd lam x,
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hW.sum_eq_one, one_mul,
    ← Finset.mul_sum]

/-- Entropy of `expFamilyWeight pfwd pbwd lam` equals $\log Z(\lambda) - \lambda m(\lambda)$. -/
theorem shannonEntropyDist_expFamilyWeight_eq [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) :
    shannonEntropyDist (expFamilyWeight pfwd pbwd lam) =
      Real.log (expFamilyPartition pfwd pbwd lam) - lam * expFamilyMoment pfwd pbwd lam := by
  have h := shannonEntropyDist_add_discreteKLDiv_eq hfwd hbwd
    (isProbDist_expFamilyWeight_of_pos hfwd hbwd lam) lam
  rw [InformationTheory.discreteKLDiv_self, add_zero, ← expFamilyMoment_def] at h
  exact h

/-- Any probability distribution `W` matching the moment $m(\lambda)$ has Shannon entropy at most
that of $W^*_\lambda$, with equality if and only if $W = W^*_\lambda$. -/
theorem maxEnt_of_expFamilyMoment_eq [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) {W : X → ℝ}
    (hW : IsProbDist W)
    (hm : ∑ x : X, W x * logOverlapStat pfwd pbwd x = expFamilyMoment pfwd pbwd lam) :
    shannonEntropyDist W ≤ shannonEntropyDist (expFamilyWeight pfwd pbwd lam) ∧
      (shannonEntropyDist W = shannonEntropyDist (expFamilyWeight pfwd pbwd lam) ↔
        W = expFamilyWeight pfwd pbwd lam) := by
  have : Nonempty X := hW.nonempty
  have hWstar : IsProbDist (expFamilyWeight pfwd pbwd lam) :=
    isProbDist_expFamilyWeight_of_pos hfwd hbwd lam
  have hpos : ∀ x, 0 < expFamilyWeight pfwd pbwd lam x := expFamilyWeight_pos hfwd hbwd lam
  have hid := shannonEntropyDist_add_discreteKLDiv_eq hfwd hbwd hW lam
  rw [hm, ← shannonEntropyDist_expFamilyWeight_eq hfwd hbwd lam] at hid
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv W (expFamilyWeight pfwd pbwd lam) :=
    InformationTheory.discreteKLDiv_nonneg hW.nonneg hWstar.nonneg hW.sum_eq_one hWstar.sum_eq_one
      fun x hx ↦ absurd hx (hpos x).ne'
  refine ⟨by linarith, ?_⟩
  rw [← discreteKLDiv_eq_zero_iff_of_pos hW hWstar hpos]
  exact ⟨fun heq ↦ by linarith, fun hkl0 ↦ by linarith⟩

end ExpFamilyAndKLDuality

section MomentDerivativeAndBijection

variable {X : Type*}

/-- The moment map $\lambda \mapsto m(\lambda)$ is everywhere differentiable with derivative equal
to the variance $\sum_x W^*_\lambda(x)\,(g(x) - m(\lambda))^2$. -/
theorem hasDerivAt_expFamilyMoment [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) :
    HasDerivAt (expFamilyMoment pfwd pbwd)
      (∑ x : X, expFamilyWeight pfwd pbwd lam x *
        (logOverlapStat pfwd pbwd x - expFamilyMoment pfwd pbwd lam) ^ 2) lam := by
  set g := logOverlapStat pfwd pbwd
  let N : ℝ → ℝ := fun t ↦ ∑ x : X, Real.exp (t * g x) * g x
  let Z : ℝ → ℝ := expFamilyPartition pfwd pbwd
  have h_exp : ∀ x : X, HasDerivAt (fun t ↦ Real.exp (t * g x)) (Real.exp (lam * g x) * g x) lam :=
    fun x ↦ by
      simpa using ((hasDerivAt_id lam).mul_const (g x)).exp
  have hZ : HasDerivAt Z (N lam) lam := by
    convert HasDerivAt.fun_sum fun x _ ↦ h_exp x
    exact expFamilyPartition_def pfwd pbwd _
  have hN : HasDerivAt N (∑ x : X, Real.exp (lam * g x) * g x ^ 2) lam := by
    have hterm : ∀ x : X,
        HasDerivAt (fun t ↦ Real.exp (t * g x) * g x) (Real.exp (lam * g x) * g x ^ 2) lam :=
      fun x ↦ by
        simpa [mul_assoc, sq] using (h_exp x).mul_const (g x)
    simpa [N] using HasDerivAt.fun_sum fun x _ ↦ hterm x
  have hdiv : HasDerivAt (fun t ↦ N t / Z t)
      (((∑ x : X, Real.exp (lam * g x) * g x ^ 2) * Z lam - N lam * N lam) / Z lam ^ 2) lam :=
    hN.div hZ (expFamilyPartition_pos pfwd pbwd lam).ne'
  have hfun : expFamilyMoment pfwd pbwd = fun t ↦ N t / Z t := by
    ext t
    rw [expFamilyMoment_def]
    simp_rw [expFamilyWeight_eq_exp_div_partition hfwd hbwd t, div_mul_eq_mul_div, ← Finset.sum_div]
    rfl
  have hZ_pos : 0 < Z lam := expFamilyPartition_pos pfwd pbwd lam
  have hZ_ne : Z lam ≠ 0 := hZ_pos.ne'
  have hWstar := isProbDist_expFamilyWeight_of_pos hfwd hbwd lam
  have hm_eq : expFamilyMoment pfwd pbwd lam = N lam / Z lam := congr_fun hfun lam
  have hmom_def : ∑ x : X, expFamilyWeight pfwd pbwd lam x * g x = expFamilyMoment pfwd pbwd lam :=
    rfl
  have hvar_eq :
      ∑ x : X, expFamilyWeight pfwd pbwd lam x * (g x - expFamilyMoment pfwd pbwd lam) ^ 2 =
        ((∑ x : X, Real.exp (lam * g x) * g x ^ 2) * Z lam - N lam * N lam) / Z lam ^ 2 := by
    have hexpand : ∀ x : X,
        expFamilyWeight pfwd pbwd lam x * (g x - expFamilyMoment pfwd pbwd lam) ^ 2 =
          expFamilyWeight pfwd pbwd lam x * g x ^ 2 -
            2 * expFamilyMoment pfwd pbwd lam * (expFamilyWeight pfwd pbwd lam x * g x) +
            expFamilyMoment pfwd pbwd lam ^ 2 * expFamilyWeight pfwd pbwd lam x := fun x ↦ by
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hmom_def, hWstar.sum_eq_one, mul_one]
    have hsq_sum : ∑ x : X, expFamilyWeight pfwd pbwd lam x * g x ^ 2 =
        (∑ x : X, Real.exp (lam * g x) * g x ^ 2) / Z lam := by
      simp_rw [expFamilyWeight_eq_exp_div_partition hfwd hbwd lam, div_mul_eq_mul_div,
        ← Finset.sum_div]
      rfl
    rw [hsq_sum, hm_eq]
    field_simp
    ring
  rw [← hfun] at hdiv
  rw [← hvar_eq] at hdiv
  exact hdiv

/-- The moment map $\lambda \mapsto m(\lambda)$ is continuous on $\mathbb{R}$. -/
theorem continuous_expFamilyMoment [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) :
    Continuous (expFamilyMoment pfwd pbwd) :=
  continuous_iff_continuousAt.2 fun lam ↦ (hasDerivAt_expFamilyMoment hfwd hbwd lam).continuousAt

/-- When $g = \log p_{\mathrm{fwd}} + \log p_{\mathrm{bwd}}$ is non-constant on $X$, the moment
map $\lambda \mapsto m(\lambda)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_expFamilyMoment [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x)
    (hnc : ∃ x y, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y) :
    StrictMono (expFamilyMoment pfwd pbwd) := by
  refine strictMono_of_deriv_pos fun lam ↦ ?_
  rw [(hasDerivAt_expFamilyMoment hfwd hbwd lam).deriv]
  obtain ⟨x, y, hxy⟩ := hnc
  have hterm_nn : ∀ z : X, 0 ≤ expFamilyWeight pfwd pbwd lam z *
      (logOverlapStat pfwd pbwd z - expFamilyMoment pfwd pbwd lam) ^ 2 := fun z ↦
    mul_nonneg (expFamilyWeight_pos hfwd hbwd lam z).le (sq_nonneg _)
  have hne : logOverlapStat pfwd pbwd x ≠ expFamilyMoment pfwd pbwd lam ∨
      logOverlapStat pfwd pbwd y ≠ expFamilyMoment pfwd pbwd lam := by
    by_contra hboth
    push Not at hboth
    exact hxy (hboth.1.trans hboth.2.symm)
  rcases hne with hx | hy
  · refine lt_of_lt_of_le (mul_pos (expFamilyWeight_pos hfwd hbwd lam x)
        (sq_pos_of_ne_zero (sub_ne_zero.2 hx)))
      (Finset.single_le_sum (fun z _ ↦ hterm_nn z) (Finset.mem_univ x))
  · refine lt_of_lt_of_le (mul_pos (expFamilyWeight_pos hfwd hbwd lam y)
        (sq_pos_of_ne_zero (sub_ne_zero.2 hy)))
      (Finset.single_le_sum (fun z _ ↦ hterm_nn z) (Finset.mem_univ y))

/-- Uniform probability distribution supported on the level set $\{x \in X : g(x) = m\}$. -/
@[expose]
def uniformOnLevel (g : X → ℝ) (m : ℝ) (x : X) : ℝ := by
  classical
  exact if g x = m then (Nat.card {y : X // g y = m} : ℝ)⁻¹ else 0

/-- Definitional unfolding of `uniformOnLevel`. -/
lemma uniformOnLevel_def (g : X → ℝ) (m : ℝ) :
    uniformOnLevel g m = fun x ↦
      by classical exact if g x = m then (Nat.card {y : X // g y = m} : ℝ)⁻¹ else 0 :=
  rfl

/-- Pointwise evaluation of `uniformOnLevel`. -/
@[simp, grind =]
lemma uniformOnLevel_apply (g : X → ℝ) (m : ℝ) (x : X) :
    uniformOnLevel g m x =
      by classical exact if g x = m then (Nat.card {y : X // g y = m} : ℝ)⁻¹ else 0 :=
  rfl

/-- On an outcome in the level set $g(x) = m$, `uniformOnLevel g m x` equals the inverse
cardinality of the level set. -/
lemma uniformOnLevel_of_eq {g : X → ℝ} {m : ℝ} {x : X} (hx : g x = m) :
    uniformOnLevel g m x = (Nat.card {y : X // g y = m} : ℝ)⁻¹ := by
  classical
  simp [uniformOnLevel_apply, hx]

/-- Off the level set $g(x) = m$, `uniformOnLevel g m x` vanishes. -/
lemma uniformOnLevel_of_ne {g : X → ℝ} {m : ℝ} {x : X} (hx : g x ≠ m) :
    uniformOnLevel g m x = 0 := by
  classical
  simp [uniformOnLevel_apply, hx]

/-- Uniform probability distribution supported on the maximizing level set
$L_{\max} = \{x \in X : g(x) = \max_y g(y)\}$ for `g = logOverlapStat pfwd pbwd`. -/
@[expose]
def uniformOnMax [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) (x : X) : ℝ :=
  uniformOnLevel (logOverlapStat pfwd pbwd)
    (Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd pbwd)) x

/-- Definitional unfolding of `uniformOnMax`. -/
lemma uniformOnMax_def [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) :
    uniformOnMax pfwd pbwd = uniformOnLevel (logOverlapStat pfwd pbwd)
      (Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd pbwd)) :=
  rfl

/-- Pointwise evaluation of `uniformOnMax`. -/
@[simp, grind =]
lemma uniformOnMax_apply [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) (x : X) :
    uniformOnMax pfwd pbwd x = uniformOnLevel (logOverlapStat pfwd pbwd)
      (Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd pbwd)) x :=
  rfl

/-- Uniform probability distribution supported on the minimizing level set
$L_{\min} = \{x \in X : g(x) = \min_y g(y)\}$ for `g = logOverlapStat pfwd pbwd`. -/
@[expose]
def uniformOnMin [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) (x : X) : ℝ :=
  uniformOnLevel (logOverlapStat pfwd pbwd)
    (Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)) x

/-- Definitional unfolding of `uniformOnMin`. -/
lemma uniformOnMin_def [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) :
    uniformOnMin pfwd pbwd = uniformOnLevel (logOverlapStat pfwd pbwd)
      (Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)) :=
  rfl

/-- Pointwise evaluation of `uniformOnMin`. -/
@[simp, grind =]
lemma uniformOnMin_apply [Fintype X] [Nonempty X] (pfwd pbwd : X → ℝ) (x : X) :
    uniformOnMin pfwd pbwd x = uniformOnLevel (logOverlapStat pfwd pbwd)
      (Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)) x :=
  rfl

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_mul_sub_sup' [Fintype X] [Nonempty X] (g : X → ℝ) (y : X) :
    Filter.Tendsto
      (fun lam : ℝ ↦ Real.exp (lam * (g y - Finset.univ.sup' Finset.univ_nonempty g)))
      Filter.atTop
      (nhds (if g y = Finset.univ.sup' Finset.univ_nonempty g then (1 : ℝ) else 0)) := by
  set gmax := Finset.univ.sup' Finset.univ_nonempty g
  by_cases hy : g y = gmax
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    have hneg : g y - gmax < 0 :=
      sub_lt_zero.mpr (lt_of_le_of_ne (Finset.le_sup' g (Finset.mem_univ y)) hy)
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg hneg)

/-- As $\lambda \to +\infty$, `expFamilyWeight pfwd pbwd lam x` converges pointwise to the uniform
distribution on the maximizing level set $L_{\max}$. -/
theorem tendsto_expFamilyWeight_atTop [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (x : X) :
    Filter.Tendsto (fun lam ↦ expFamilyWeight pfwd pbwd lam x) Filter.atTop
      (nhds (uniformOnMax pfwd pbwd x)) := by
  classical
  set g := logOverlapStat pfwd pbwd
  set gmax := Finset.univ.sup' Finset.univ_nonempty g
  have hrewrite : ∀ lam : ℝ, expFamilyWeight pfwd pbwd lam x =
      Real.exp (lam * (g x - gmax)) / ∑ y : X, Real.exp (lam * (g y - gmax)) := fun lam ↦ by
    rw [expFamilyWeight_eq_exp_div_partition hfwd hbwd lam x, expFamilyPartition_def]
    have hshift : ∀ y : X, Real.exp (lam * (g y - gmax)) =
        Real.exp (lam * g y) / Real.exp (lam * gmax) := fun y ↦ by
      rw [mul_sub, Real.exp_sub]
    simp_rw [hshift, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ (Real.exp_pos _).ne']
  simp_rw [hrewrite]
  have hnum := tendsto_exp_mul_sub_sup' g x
  have hden : Filter.Tendsto (fun lam : ℝ ↦ ∑ y : X, Real.exp (lam * (g y - gmax))) Filter.atTop
      (nhds (∑ y : X, if g y = gmax then (1 : ℝ) else 0)) :=
    tendsto_finset_sum' Finset.univ fun y _ ↦ tendsto_exp_mul_sub_sup' g y
  have hsum_card : (∑ y : X, if g y = gmax then (1 : ℝ) else 0) =
      (Nat.card {y : X // g y = gmax} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rfl
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hcard_pos : 0 < Nat.card {y : X // g y = gmax} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨⟨y₀, hy₀.symm⟩⟩
  have hden_ne : (∑ y : X, if g y = gmax then (1 : ℝ) else 0) ≠ 0 := by
    rw [hsum_card]
    exact Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hratio : (if g x = gmax then (1 : ℝ) else 0) /
      (∑ y : X, if g y = gmax then (1 : ℝ) else 0) = uniformOnMax pfwd pbwd x := by
    rw [hsum_card, uniformOnMax_apply]
    dsimp only [g, gmax]
    by_cases hx : logOverlapStat pfwd pbwd x =
        Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd pbwd)
    · simp only [hx, ↓reduceIte, one_div]
      exact (uniformOnLevel_of_eq hx).symm
    · simp only [hx, ↓reduceIte, zero_div]
      exact (uniformOnLevel_of_ne hx).symm
  rw [← hratio]
  exact hnum.div hden hden_ne

private lemma expFamilyWeight_neg_eq_inv [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (lam : ℝ) :
    expFamilyWeight pfwd pbwd (-lam) =
      expFamilyWeight (fun x ↦ (pfwd x)⁻¹) (fun x ↦ (pbwd x)⁻¹) lam := by
  ext x
  have hfwd' : ∀ y, 0 < (pfwd y)⁻¹ := fun y ↦ inv_pos.2 (hfwd y)
  have hbwd' : ∀ y, 0 < (pbwd y)⁻¹ := fun y ↦ inv_pos.2 (hbwd y)
  rw [expFamilyWeight_eq_exp_div_partition hfwd hbwd (-lam) x,
    expFamilyWeight_eq_exp_div_partition hfwd' hbwd' lam x,
    expFamilyPartition_def, expFamilyPartition_def]
  have hlog : ∀ y : X, lam * logOverlapStat (fun z ↦ (pfwd z)⁻¹) (fun z ↦ (pbwd z)⁻¹) y =
      (-lam) * logOverlapStat pfwd pbwd y := fun y ↦ by
    simp only [logOverlapStat_apply, Real.log_inv]
    ring
  simp_rw [hlog]

private lemma sup'_neg_eq_neg_inf' [Fintype X] [Nonempty X] (g : X → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun x ↦ -g x) =
      -Finset.univ.inf' Finset.univ_nonempty g := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x hx ↦ neg_le_neg (Finset.inf'_le g hx)
  · rw [neg_le]
    exact Finset.le_inf' _ _ fun x hx ↦ by
      simpa using neg_le_neg (Finset.le_sup' (fun y ↦ -g y) hx)

/-- As $\lambda \to -\infty$, `expFamilyWeight pfwd pbwd lam x` converges pointwise to the uniform
distribution on the minimizing level set $L_{\min}$. -/
theorem tendsto_expFamilyWeight_atBot [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (x : X) :
    Filter.Tendsto (fun lam ↦ expFamilyWeight pfwd pbwd lam x) Filter.atBot
      (nhds (uniformOnMin pfwd pbwd x)) := by
  let pfwd' : X → ℝ := fun y ↦ (pfwd y)⁻¹
  let pbwd' : X → ℝ := fun y ↦ (pbwd y)⁻¹
  have hfwd' : ∀ y, 0 < pfwd' y := fun y ↦ inv_pos.2 (hfwd y)
  have hbwd' : ∀ y, 0 < pbwd' y := fun y ↦ inv_pos.2 (hbwd y)
  have ht := tendsto_expFamilyWeight_atTop hfwd' hbwd' x
  have hinv_eq : uniformOnMax pfwd' pbwd' x = uniformOnMin pfwd pbwd x := by
    have hg' : logOverlapStat pfwd' pbwd' = fun y ↦ -logOverlapStat pfwd pbwd y := by
      ext y
      simp only [pfwd', pbwd', logOverlapStat_apply, Real.log_inv]
      ring
    have hg_pt : ∀ y : X, logOverlapStat pfwd' pbwd' y = -logOverlapStat pfwd pbwd y := fun y ↦
      congr_fun hg' y
    have hsup' : Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd' pbwd') =
        -Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd) := by
      rw [hg', sup'_neg_eq_neg_inf']
    have heqv : {y : X // logOverlapStat pfwd' pbwd' y =
        Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd' pbwd')} ≃
        {y : X // logOverlapStat pfwd pbwd y =
          Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)} :=
      { toFun := fun y ↦ ⟨y.1, by
          calc logOverlapStat pfwd pbwd y.1
              = -logOverlapStat pfwd' pbwd' y.1 := by rw [hg_pt, neg_neg]
            _ = -Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd' pbwd') := by rw [y.2]
            _ = Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd) := by
              rw [hsup', neg_neg]⟩
        invFun := fun y ↦ ⟨y.1, by
          have hy := y.2
          rw [hsup', hg_pt, neg_inj]
          exact hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : Nat.card {y : X // logOverlapStat pfwd' pbwd' y =
        Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd' pbwd')} =
        Nat.card {y : X // logOverlapStat pfwd pbwd y =
          Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)} :=
      Nat.card_congr heqv
    by_cases hx : logOverlapStat pfwd pbwd x =
        Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)
    · have hx' : logOverlapStat pfwd' pbwd' x =
          Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd' pbwd') := by
        rw [hsup', hg_pt, neg_inj]
        exact hx
      rw [uniformOnMax_apply, uniformOnLevel_of_eq hx', uniformOnMin_apply,
        uniformOnLevel_of_eq hx, hcard]
    · have hx' : logOverlapStat pfwd' pbwd' x ≠
          Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd' pbwd') := by
        rw [hsup', hg_pt, ne_eq, neg_inj]
        exact hx
      rw [uniformOnMax_apply, uniformOnLevel_of_ne hx', uniformOnMin_apply,
        uniformOnLevel_of_ne hx]
  rw [hinv_eq] at ht
  have ht' : Filter.Tendsto (fun lam ↦ expFamilyWeight pfwd pbwd (-lam) x) Filter.atTop
      (nhds (uniformOnMin pfwd pbwd x)) := by
    refine ht.congr fun lam ↦ ?_
    exact (congr_fun (expFamilyWeight_neg_eq_inv hfwd hbwd lam) x).symm
  exact Filter.tendsto_comp_neg_atTop_iff.1 ht'

private lemma isProbDist_uniformOnLevel [Fintype X] {g : X → ℝ} {m : ℝ}
    (hne : ∃ x : X, g x = m) :
    IsProbDist (uniformOnLevel g m) := by
  classical
  have : Fintype {y : X // g y = m} := Subtype.fintype _
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos : 0 < (Nat.card {y : X // g y = m} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨⟨x₀, hx₀⟩⟩
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [uniformOnLevel_apply]
    split_ifs
    · exact inv_nonneg.mpr hpos.le
    · exact le_rfl
  · simp_rw [uniformOnLevel_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype, mul_inv_cancel₀]
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hpos.ne'

private lemma sum_uniformOnLevel_mul [Fintype X] {g : X → ℝ} {m : ℝ} (hne : ∃ x : X, g x = m) :
    ∑ x : X, uniformOnLevel g m x * g x = m := by
  have hprob := isProbDist_uniformOnLevel hne
  have hterm : ∀ x : X, uniformOnLevel g m x * g x = uniformOnLevel g m x * m := fun x ↦ by
    by_cases hx : g x = m
    · rw [hx]
    · rw [uniformOnLevel_of_ne hx, zero_mul, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul, hprob.sum_eq_one, one_mul]

/-- As $\lambda \to +\infty$, `expFamilyMoment pfwd pbwd lam` converges to the maximum value of
`logOverlapStat pfwd pbwd` on $X$. -/
theorem tendsto_expFamilyMoment_atTop [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) :
    Filter.Tendsto (expFamilyMoment pfwd pbwd) Filter.atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd pbwd))) := by
  set g := logOverlapStat pfwd pbwd
  set gmax := Finset.univ.sup' Finset.univ_nonempty g
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hlim : ∑ x : X, uniformOnMax pfwd pbwd x * g x = gmax := by
    simpa only [uniformOnMax_apply] using sum_uniformOnLevel_mul ⟨x₀, hx₀.symm⟩
  rw [← hlim]
  rw [show expFamilyMoment pfwd pbwd =
      fun lam ↦ ∑ x : X, expFamilyWeight pfwd pbwd lam x * g x from
    funext (expFamilyMoment_def pfwd pbwd)]
  exact tendsto_finset_sum' Finset.univ fun x _ ↦
    (tendsto_expFamilyWeight_atTop hfwd hbwd x).mul_const (g x)

/-- As $\lambda \to -\infty$, `expFamilyMoment pfwd pbwd lam` converges to the minimum value of
`logOverlapStat pfwd pbwd` on $X$. -/
theorem tendsto_expFamilyMoment_atBot [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) :
    Filter.Tendsto (expFamilyMoment pfwd pbwd) Filter.atBot
      (nhds (Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd))) := by
  set g := logOverlapStat pfwd pbwd
  set gmin := Finset.univ.inf' Finset.univ_nonempty g
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hlim : ∑ x : X, uniformOnMin pfwd pbwd x * g x = gmin := by
    simpa only [uniformOnMin_apply] using sum_uniformOnLevel_mul ⟨x₀, hx₀.symm⟩
  rw [← hlim]
  rw [show expFamilyMoment pfwd pbwd =
      fun lam ↦ ∑ x : X, expFamilyWeight pfwd pbwd lam x * g x from
    funext (expFamilyMoment_def pfwd pbwd)]
  exact tendsto_finset_sum' Finset.univ fun x _ ↦
    (tendsto_expFamilyWeight_atBot hfwd hbwd x).mul_const (g x)

/-- On a finite nonempty type, the convex hull of the range of `g : X → ℝ` equals the closed
interval between its minimum and maximum values. -/
theorem convexHull_range_eq_Icc [Fintype X] [Nonempty X] (g : X → ℝ) :
    convexHull ℝ (Set.range g) =
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty g)
        (Finset.univ.sup' Finset.univ_nonempty g) := by
  set gmin := Finset.univ.inf' Finset.univ_nonempty g
  set gmax := Finset.univ.sup' Finset.univ_nonempty g
  apply Set.Subset.antisymm
  · refine convexHull_min (fun y hy ↦ ?_) (convex_Icc gmin gmax)
    obtain ⟨x, rfl⟩ := hy
    exact ⟨Finset.inf'_le g (Finset.mem_univ x), Finset.le_sup' g (Finset.mem_univ x)⟩
  · intro m hm
    obtain ⟨xmin, _, hxmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
    obtain ⟨xmax, _, hxmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    have hmin_mem : gmin ∈ Set.range g := ⟨xmin, hxmin.symm⟩
    have hmax_mem : gmax ∈ Set.range g := ⟨xmax, hxmax.symm⟩
    rcases eq_or_lt_of_le (hm.1.trans hm.2) with heq | hlt
    · have hm_eq : m = gmin := le_antisymm (hm.2.trans_eq heq.symm) hm.1
      rw [hm_eq]
      exact subset_convexHull ℝ (Set.range g) hmin_mem
    · have hsub : ({gmin, gmax} : Set ℝ) ⊆ Set.range g := by
        intro y hy
        rcases hy with rfl | rfl
        · exact hmin_mem
        · exact hmax_mem
      refine convexHull_mono hsub ?_
      rw [convexHull_pair, segment_eq_image]
      refine ⟨(m - gmin) / (gmax - gmin), ⟨div_nonneg (sub_nonneg.2 hm.1) (sub_pos.2 hlt).le,
        div_le_one_of_le₀ (sub_le_sub_right hm.2 gmin) (sub_pos.2 hlt).le⟩, ?_⟩
      have hne : gmax - gmin ≠ 0 := (sub_pos.2 hlt).ne'
      simp only [smul_eq_mul]
      field_simp
      ring

/-- On a finite nonempty type, the interior of the convex hull of the range of `g : X → ℝ` equals
the open interval $(\min_x g(x), \max_x g(x))$. -/
theorem interior_convexHull_range_eq_Ioo [Fintype X] [Nonempty X] (g : X → ℝ) :
    interior (convexHull ℝ (Set.range g)) =
      Set.Ioo (Finset.univ.inf' Finset.univ_nonempty g)
        (Finset.univ.sup' Finset.univ_nonempty g) := by
  rw [convexHull_range_eq_Icc g, interior_Icc]

/-- When $g = \log p_{\mathrm{fwd}} + \log p_{\mathrm{bwd}}$ is non-constant on $X$, the
exponential-family moment map $\lambda \mapsto m(\lambda)$ is a bijection from $\mathbb{R}$ onto
the interior of the convex hull of $g(X)$. -/
theorem bijOn_expFamilyMoment [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x)
    (hnc : ∃ x y, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y) :
    Set.BijOn (expFamilyMoment pfwd pbwd) Set.univ
      (interior (convexHull ℝ (Set.range (logOverlapStat pfwd pbwd)))) := by
  set g := logOverlapStat pfwd pbwd
  set gmin := Finset.univ.inf' Finset.univ_nonempty g
  set gmax := Finset.univ.sup' Finset.univ_nonempty g
  have hstrict := strictMono_expFamilyMoment hfwd hbwd hnc
  have hcont := continuous_expFamilyMoment hfwd hbwd
  have htop := tendsto_expFamilyMoment_atTop hfwd hbwd
  have hbot := tendsto_expFamilyMoment_atBot hfwd hbwd
  rw [interior_convexHull_range_eq_Ioo g]
  refine ⟨fun lam _ ↦ ⟨?_, ?_⟩, hstrict.injective.injOn, fun m hm ↦ ?_⟩
  · have hle : gmin ≤ expFamilyMoment pfwd pbwd (lam - 1) := by
      refine le_of_tendsto hbot ?_
      filter_upwards [Filter.eventually_le_atBot (lam - 1)] with t ht
      exact hstrict.monotone ht
    exact lt_of_le_of_lt hle (hstrict (sub_one_lt lam))
  · have hle : expFamilyMoment pfwd pbwd (lam + 1) ≤ gmax := by
      refine ge_of_tendsto htop ?_
      filter_upwards [Filter.eventually_ge_atTop (lam + 1)] with t ht
      exact hstrict.monotone ht
    exact lt_of_lt_of_le (hstrict (lt_add_one lam)) hle
  · have ha_ev : ∀ᶠ t in Filter.atBot, expFamilyMoment pfwd pbwd t < m :=
      hbot (Iio_mem_nhds hm.1)
    have hb_ev : ∀ᶠ t in Filter.atTop, m < expFamilyMoment pfwd pbwd t :=
      htop (Ioi_mem_nhds hm.2)
    obtain ⟨a, ha⟩ := ha_ev.exists
    obtain ⟨b, hb⟩ := hb_ev.exists
    have hab : a ≤ b := (hstrict.lt_iff_lt.1 (ha.trans hb)).le
    obtain ⟨lam, _, hlam⟩ :=
      intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨lam, Set.mem_univ lam, hlam⟩

end MomentDerivativeAndBijection

section MainMaxEnt

variable {X : Type*}

private lemma maxEnt_uniformOnLevel [Fintype X] {g : X → ℝ} {m : ℝ} (hne : ∃ x : X, g x = m)
    {W : X → ℝ} (hW : IsProbDist W) (hsupp : ∀ x : X, g x ≠ m → W x = 0) :
    shannonEntropyDist W ≤ shannonEntropyDist (uniformOnLevel g m) ∧
      (shannonEntropyDist W = shannonEntropyDist (uniformOnLevel g m) ↔
        W = uniformOnLevel g m) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty {x : X // g x = m} := ⟨⟨x₀, hx₀⟩⟩
  let WS : {x : X // g x = m} → ℝ := fun s ↦ W s.1
  have hWS : IsProbDist WS := by
    refine isProbDist_iff.mpr ⟨fun s ↦ hW.nonneg s.1, ?_⟩
    rw [← hW.sum_eq_one, ← Fintype.sum_subtype_add_sum_subtype (fun x ↦ g x = m) W]
    have hzero : ∑ s : {x : X // ¬g x = m}, W s.1 = 0 :=
      Finset.sum_eq_zero fun s _ ↦ hsupp s.1 s.2
    rw [hzero, add_zero]
  have hu_eq : ∀ s : {x : X // g x = m}, uniformOnLevel g m s.1 =
      uniformWeight {x : X // g x = m} s := fun s ↦ by
    rw [uniformOnLevel_of_eq s.2, uniformWeight_apply, Nat.card_eq_fintype_card]
  have hH_W : shannonEntropyDist W = shannonEntropyDist WS := by
    rw [shannonEntropyDist_def, shannonEntropyDist_def,
      ← Fintype.sum_subtype_add_sum_subtype (fun x ↦ g x = m) (fun x ↦ Real.negMulLog (W x))]
    have hzero : ∑ s : {x : X // ¬g x = m}, Real.negMulLog (W s.1) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [hsupp s.1 s.2]
    rw [hzero, add_zero]
  have hH_u : shannonEntropyDist (uniformOnLevel g m) =
      shannonEntropyDist (uniformWeight {x : X // g x = m}) := by
    rw [shannonEntropyDist_def, shannonEntropyDist_def,
      ← Fintype.sum_subtype_add_sum_subtype (fun x ↦ g x = m)
        (fun x ↦ Real.negMulLog (uniformOnLevel g m x))]
    have hzero : ∑ s : {x : X // ¬g x = m}, Real.negMulLog (uniformOnLevel g m s.1) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [uniformOnLevel_of_ne s.2]; simp
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hu_eq s]
  have hu_ent : shannonEntropyDist (uniformWeight {x : X // g x = m}) =
      Real.log (Fintype.card {x : X // g x = m}) :=
    (shannonEntropyDist_eq_log_card_iff (isProbDist_uniformWeight {x : X // g x = m})).2 rfl
  rw [hH_W, hH_u, hu_ent]
  refine ⟨shannonEntropyDist_le_log_card hWS, ?_⟩
  rw [shannonEntropyDist_eq_log_card_iff hWS]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ funext fun s ↦ ?_⟩
  · by_cases hx : g x = m
    · have h1 := congr_fun h ⟨x, hx⟩
      dsimp only [WS] at h1
      rwa [← hu_eq ⟨x, hx⟩] at h1
    · rw [hsupp x hx, uniformOnLevel_of_ne hx]
  · dsimp only [WS]
    rw [← hu_eq s]
    exact congr_fun h s.1

private lemma isProbDist_sum_mul_eq_sup'_iff [Fintype X] [Nonempty X] (g : X → ℝ) {W : X → ℝ}
    (hW : IsProbDist W) :
    ∑ x : X, W x * g x = Finset.univ.sup' Finset.univ_nonempty g ↔
      ∀ x : X, g x ≠ Finset.univ.sup' Finset.univ_nonempty g → W x = 0 := by
  set gmax := Finset.univ.sup' Finset.univ_nonempty g
  refine ⟨fun hm x hne ↦ ?_, fun hsupp ↦ ?_⟩
  · have hnn : ∀ y : X, 0 ≤ W y * (gmax - g y) := fun y ↦
      mul_nonneg (hW.nonneg y) (sub_nonneg.2 (Finset.le_sup' g (Finset.mem_univ y)))
    have hsum0 : ∑ y : X, W y * (gmax - g y) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW.sum_eq_one, one_mul, hm,
        sub_self]
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).1 hsum0 x (Finset.mem_univ x)
    exact (mul_eq_zero.1 hxy).resolve_right (sub_ne_zero.2 hne.symm)
  · have hterm : ∀ x : X, W x * g x = W x * gmax := fun x ↦ by
      by_cases hx : g x = gmax
      · rw [hx]
      · rw [hsupp x hx, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, hW.sum_eq_one, one_mul]

private lemma isProbDist_sum_mul_eq_inf'_iff [Fintype X] [Nonempty X] (g : X → ℝ) {W : X → ℝ}
    (hW : IsProbDist W) :
    ∑ x : X, W x * g x = Finset.univ.inf' Finset.univ_nonempty g ↔
      ∀ x : X, g x ≠ Finset.univ.inf' Finset.univ_nonempty g → W x = 0 := by
  set gmin := Finset.univ.inf' Finset.univ_nonempty g
  refine ⟨fun hm x hne ↦ ?_, fun hsupp ↦ ?_⟩
  · have hnn : ∀ y : X, 0 ≤ W y * (g y - gmin) := fun y ↦
      mul_nonneg (hW.nonneg y) (sub_nonneg.2 (Finset.inf'_le g (Finset.mem_univ y)))
    have hsum0 : ∑ y : X, W y * (g y - gmin) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW.sum_eq_one, one_mul, hm,
        sub_self]
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).1 hsum0 x (Finset.mem_univ x)
    exact (mul_eq_zero.1 hxy).resolve_right (sub_ne_zero.2 hne)
  · have hterm : ∀ x : X, W x * g x = W x * gmin := fun x ↦ by
      by_cases hx : g x = gmin
      · rw [hx]
      · rw [hsupp x hx, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, hW.sum_eq_one, one_mul]

/-- **Maximum-entropy characterization (interior regime)**: when $g = \log p_{\mathrm{fwd}} +
\log p_{\mathrm{bwd}}$ is non-constant on $X$ and $m$ lies in the interior of the convex hull
of $g(X)$, there is a unique multiplier $\lambda \in \mathbb{R}$ with $m(\lambda) = m$, and
$W^*_\lambda = \mathrm{expFamilyWeight}\,p_{\mathrm{fwd}}\,p_{\mathrm{bwd}}\,\lambda$ is feasible
and uniquely maximizes Shannon entropy over all probability distributions $W$ satisfying
$\sum_x W(x)\,g(x) = m$. -/
theorem maxEnt_interior_unique [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x)
    (hnc : ∃ x y, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y)
    {m : ℝ} (hm : m ∈ interior (convexHull ℝ (Set.range (logOverlapStat pfwd pbwd)))) :
    ∃ lam : ℝ,
      expFamilyMoment pfwd pbwd lam = m ∧
      (∀ lam' : ℝ, expFamilyMoment pfwd pbwd lam' = m → lam' = lam) ∧
      IsProbDist (expFamilyWeight pfwd pbwd lam) ∧
      (∑ x : X, expFamilyWeight pfwd pbwd lam x * logOverlapStat pfwd pbwd x = m) ∧
      (∀ W : X → ℝ, IsProbDist W →
        ∑ x : X, W x * logOverlapStat pfwd pbwd x = m →
        shannonEntropyDist W ≤ shannonEntropyDist (expFamilyWeight pfwd pbwd lam) ∧
          (shannonEntropyDist W = shannonEntropyDist (expFamilyWeight pfwd pbwd lam) ↔
            W = expFamilyWeight pfwd pbwd lam)) := by
  have hbij := bijOn_expFamilyMoment hfwd hbwd hnc
  obtain ⟨lam, _, hlam⟩ := hbij.surjOn hm
  refine ⟨lam, hlam, fun lam' hlam' ↦ ?_, isProbDist_expFamilyWeight_of_pos hfwd hbwd lam,
    by simpa only [expFamilyMoment_def] using hlam, fun W hW hWm ↦ ?_⟩
  · exact hbij.injOn (Set.mem_univ lam') (Set.mem_univ lam) (hlam'.trans hlam.symm)
  · exact maxEnt_of_expFamilyMoment_eq hfwd hbwd lam hW (hWm.trans hlam.symm)

/-- **Maximum-entropy characterization (upper extremal regime)**: when $g$ is non-constant, no
finite $\lambda$ achieves $m(\lambda) = \max_x g(x)$, every feasible distribution vanishes off
the maximizing level set $L_{\max} = \{x \in X : g(x) = \max_y g(y)\}$, the uniform distribution
`uniformOnMax pfwd pbwd` on $L_{\max}$ is the unique entropy maximizer among feasible
distributions, and $W^*_\lambda \to \mathrm{uniformOnMax}$ pointwise as $\lambda \to +\infty$. -/
theorem maxEnt_extreme_max [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x)
    (hnc : ∃ x y, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y) :
    let gmax := Finset.univ.sup' Finset.univ_nonempty (logOverlapStat pfwd pbwd)
    (∀ lam : ℝ, expFamilyMoment pfwd pbwd lam ≠ gmax) ∧
      IsProbDist (uniformOnMax pfwd pbwd) ∧
      (∑ x : X, uniformOnMax pfwd pbwd x * logOverlapStat pfwd pbwd x = gmax) ∧
      (∀ W : X → ℝ, IsProbDist W →
        ∑ x : X, W x * logOverlapStat pfwd pbwd x = gmax →
        (∀ x : X, logOverlapStat pfwd pbwd x ≠ gmax → W x = 0) ∧
          shannonEntropyDist W ≤ shannonEntropyDist (uniformOnMax pfwd pbwd) ∧
          (shannonEntropyDist W = shannonEntropyDist (uniformOnMax pfwd pbwd) ↔
            W = uniformOnMax pfwd pbwd)) ∧
      (∀ x : X, Filter.Tendsto (fun lam ↦ expFamilyWeight pfwd pbwd lam x) Filter.atTop
        (nhds (uniformOnMax pfwd pbwd x))) := by
  intro gmax
  set g := logOverlapStat pfwd pbwd
  have hbij := bijOn_expFamilyMoment hfwd hbwd hnc
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have hne : ∃ x : X, g x = gmax := ⟨x₀, hx₀.symm⟩
  refine ⟨fun lam hlam ↦ ?_, ?_, ?_, fun W hW hm ↦ ?_,
    fun x ↦ tendsto_expFamilyWeight_atTop hfwd hbwd x⟩
  · have hmem := hbij.mapsTo (Set.mem_univ lam)
    rw [interior_convexHull_range_eq_Ioo g] at hmem
    exact (hmem.2.ne) hlam
  · simpa only [uniformOnMax_def] using isProbDist_uniformOnLevel hne
  · simpa only [uniformOnMax_apply] using sum_uniformOnLevel_mul hne
  · have hsupp := (isProbDist_sum_mul_eq_sup'_iff g hW).1 hm
    refine ⟨hsupp, ?_⟩
    simpa only [uniformOnMax_def] using maxEnt_uniformOnLevel hne hW hsupp

/-- **Maximum-entropy characterization (lower extremal regime)**: when $g$ is non-constant, no
finite $\lambda$ achieves $m(\lambda) = \min_x g(x)$, every feasible distribution vanishes off
the minimizing level set $L_{\min} = \{x \in X : g(x) = \min_y g(y)\}$, the uniform distribution
`uniformOnMin pfwd pbwd` on $L_{\min}$ is the unique entropy maximizer among feasible
distributions, and $W^*_\lambda \to \mathrm{uniformOnMin}$ pointwise as $\lambda \to -\infty$. -/
theorem maxEnt_extreme_min [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x)
    (hnc : ∃ x y, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y) :
    let gmin := Finset.univ.inf' Finset.univ_nonempty (logOverlapStat pfwd pbwd)
    (∀ lam : ℝ, expFamilyMoment pfwd pbwd lam ≠ gmin) ∧
      IsProbDist (uniformOnMin pfwd pbwd) ∧
      (∑ x : X, uniformOnMin pfwd pbwd x * logOverlapStat pfwd pbwd x = gmin) ∧
      (∀ W : X → ℝ, IsProbDist W →
        ∑ x : X, W x * logOverlapStat pfwd pbwd x = gmin →
        (∀ x : X, logOverlapStat pfwd pbwd x ≠ gmin → W x = 0) ∧
          shannonEntropyDist W ≤ shannonEntropyDist (uniformOnMin pfwd pbwd) ∧
          (shannonEntropyDist W = shannonEntropyDist (uniformOnMin pfwd pbwd) ↔
            W = uniformOnMin pfwd pbwd)) ∧
      (∀ x : X, Filter.Tendsto (fun lam ↦ expFamilyWeight pfwd pbwd lam x) Filter.atBot
        (nhds (uniformOnMin pfwd pbwd x))) := by
  intro gmin
  set g := logOverlapStat pfwd pbwd
  have hbij := bijOn_expFamilyMoment hfwd hbwd hnc
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hne : ∃ x : X, g x = gmin := ⟨x₀, hx₀.symm⟩
  refine ⟨fun lam hlam ↦ ?_, ?_, ?_, fun W hW hm ↦ ?_,
    fun x ↦ tendsto_expFamilyWeight_atBot hfwd hbwd x⟩
  · have hmem := hbij.mapsTo (Set.mem_univ lam)
    rw [interior_convexHull_range_eq_Ioo g] at hmem
    exact (hmem.1.ne') hlam
  · simpa only [uniformOnMin_def] using isProbDist_uniformOnLevel hne
  · simpa only [uniformOnMin_apply] using sum_uniformOnLevel_mul hne
  · have hsupp := (isProbDist_sum_mul_eq_inf'_iff g hW).1 hm
    refine ⟨hsupp, ?_⟩
    simpa only [uniformOnMin_def] using maxEnt_uniformOnLevel hne hW hsupp

/-- **Degenerate constant-statistic regime**: when $g = \log p_{\mathrm{fwd}} +
\log p_{\mathrm{bwd}}$ is constant on a nonempty finite space $X$, the convex hull is a
singleton $\{c\}$ with empty interior, every distribution has moment $c$, every
$\lambda \in \mathbb{R}$ yields `uniformWeight X` with moment $c$, and `uniformWeight X` is the
unique Shannon-entropy maximizer. -/
theorem maxEnt_constant_degenerate [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x)
    (hconst : ∀ x y, logOverlapStat pfwd pbwd x = logOverlapStat pfwd pbwd y) :
    ∃ c : ℝ,
      (∀ x : X, logOverlapStat pfwd pbwd x = c) ∧
      convexHull ℝ (Set.range (logOverlapStat pfwd pbwd)) = {c} ∧
      interior (convexHull ℝ (Set.range (logOverlapStat pfwd pbwd))) = ∅ ∧
      (∀ W : X → ℝ, IsProbDist W → ∑ x : X, W x * logOverlapStat pfwd pbwd x = c) ∧
      (∀ lam : ℝ,
        expFamilyWeight pfwd pbwd lam = uniformWeight X ∧
        expFamilyMoment pfwd pbwd lam = c) ∧
      IsProbDist (uniformWeight X) ∧
      (∀ W : X → ℝ, IsProbDist W →
        shannonEntropyDist W ≤ shannonEntropyDist (uniformWeight X) ∧
          (shannonEntropyDist W = shannonEntropyDist (uniformWeight X) ↔
            W = uniformWeight X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set g := logOverlapStat pfwd pbwd
  let c : ℝ := g x₀
  have hgc : ∀ x : X, g x = c := fun x ↦ hconst x x₀
  have hmin : Finset.univ.inf' Finset.univ_nonempty g = c := by
    apply le_antisymm
    · exact Finset.inf'_le g (Finset.mem_univ x₀)
    · exact Finset.le_inf' _ _ fun x _ ↦ (hgc x).ge
  have hmax : Finset.univ.sup' Finset.univ_nonempty g = c := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x _ ↦ (hgc x).le
    · exact Finset.le_sup' g (Finset.mem_univ x₀)
  have hhull : convexHull ℝ (Set.range g) = {c} := by
    rw [convexHull_range_eq_Icc, hmin, hmax, Set.Icc_self]
  have hint : interior (convexHull ℝ (Set.range g)) = ∅ := by
    rw [interior_convexHull_range_eq_Ioo, hmin, hmax, Set.Ioo_self]
  have hmom_all : ∀ W : X → ℝ, IsProbDist W → ∑ x : X, W x * g x = c := fun W hW ↦ by
    simp_rw [hgc, ← Finset.sum_mul, hW.sum_eq_one, one_mul]
  have hfam : ∀ lam : ℝ,
      expFamilyWeight pfwd pbwd lam = uniformWeight X ∧ expFamilyMoment pfwd pbwd lam = c :=
    fun lam ↦ by
      have hw : expFamilyWeight pfwd pbwd lam = uniformWeight X := by
        ext x
        rw [expFamilyWeight_eq_exp_div_partition hfwd hbwd lam x, expFamilyPartition_def]
        have hgc' : ∀ y : X, logOverlapStat pfwd pbwd y = c := hgc
        simp_rw [hgc', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card X : ℝ) (Real.exp (lam * c)),
          div_mul_cancel_left₀ (Real.exp_pos (lam * c)).ne', uniformWeight_apply]
      refine ⟨hw, ?_⟩
      rw [expFamilyMoment_def, hw]
      exact hmom_all (uniformWeight X) (isProbDist_uniformWeight X)
  have hu := isProbDist_uniformWeight X
  have hu_ent : shannonEntropyDist (uniformWeight X) = Real.log (Fintype.card X) :=
    (shannonEntropyDist_eq_log_card_iff hu).2 rfl
  refine ⟨c, hgc, hhull, hint, hmom_all, hfam, hu, fun W hW ↦ ?_⟩
  rw [hu_ent]
  exact ⟨shannonEntropyDist_le_log_card hW, shannonEntropyDist_eq_log_card_iff hW⟩

/-- In every case, the $\lambda = 1$ member of the exponential family coincides with
`dbciOperator`. -/
theorem maxEnt_one_eq_dbciOperator [Fintype X] (pfwd pbwd : X → ℝ) :
    expFamilyWeight pfwd pbwd 1 = dbciOperator pfwd pbwd :=
  expFamilyWeight_one pfwd pbwd

end MainMaxEnt

section Interpretation

variable {X : Type*}

/-- At $\lambda = 0$, the maximum-entropy member reduces to `uniformWeight X`. -/
theorem expFamilyWeight_zero_eq_uniform [Fintype X] (pfwd pbwd : X → ℝ) :
    expFamilyWeight pfwd pbwd 0 = uniformWeight X :=
  expFamilyWeight_zero pfwd pbwd

/-- At $\lambda = 0$, `expFamilyMoment pfwd pbwd 0` equals the uniform-average log-overlap
moment. -/
theorem expFamilyMoment_zero [Fintype X] (pfwd pbwd : X → ℝ) :
    expFamilyMoment pfwd pbwd 0 =
      ∑ x : X, uniformWeight X x * logOverlapStat pfwd pbwd x := by
  rw [expFamilyMoment_def, expFamilyWeight_zero]

/-- Strict likelihood-ratio amplification along the exponential family: if $p_{\mathrm{fwd}}(x)\,
p_{\mathrm{bwd}}(x) < p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)$ on strictly positive weights, then
for any $\lambda_1 < \lambda_2$, the odds ratio $W^*_\lambda(y) / W^*_\lambda(x)$ strictly
increases from $\lambda_1$ to $\lambda_2$. -/
theorem expFamilyWeight_div_lt_div_of_lt [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ z, 0 < pfwd z) (hbwd : ∀ z, 0 < pbwd z)
    {x y : X} (hxy : pfwd x * pbwd x < pfwd y * pbwd y) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) :
    expFamilyWeight pfwd pbwd lam₁ y / expFamilyWeight pfwd pbwd lam₁ x <
      expFamilyWeight pfwd pbwd lam₂ y / expFamilyWeight pfwd pbwd lam₂ x := by
  have : Nonempty X := ⟨x⟩
  have hZ_pos : ∀ lam : ℝ, 0 < expFamilyPartition pfwd pbwd lam :=
    expFamilyPartition_pos pfwd pbwd
  have hratio : ∀ lam : ℝ, expFamilyWeight pfwd pbwd lam y / expFamilyWeight pfwd pbwd lam x =
      Real.exp (lam * (logOverlapStat pfwd pbwd y - logOverlapStat pfwd pbwd x)) := fun lam ↦ by
    rw [expFamilyWeight_eq_exp_div_partition hfwd hbwd lam y,
      expFamilyWeight_eq_exp_div_partition hfwd hbwd lam x,
      div_div_div_cancel_right₀ (hZ_pos lam).ne', ← Real.exp_sub, ← mul_sub]
  rw [hratio lam₁, hratio lam₂, Real.exp_lt_exp]
  have hdiff_pos : 0 < logOverlapStat pfwd pbwd y - logOverlapStat pfwd pbwd x := by
    rw [logOverlapStat_eq_log_mul (hfwd y) (hbwd y), logOverlapStat_eq_log_mul (hfwd x) (hbwd x),
      sub_pos]
    exact Real.log_lt_log (mul_pos (hfwd x) (hbwd x)) hxy
  exact mul_lt_mul_of_pos_right hlam hdiff_pos

/-- For $\lambda > 1$, `expFamilyWeight pfwd pbwd lam` amplifies the odds ratio of larger-product
outcomes strictly beyond `dbciOperator pfwd pbwd`. -/
theorem dbciOperator_div_lt_expFamilyWeight_div_of_one_lt [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ z, 0 < pfwd z) (hbwd : ∀ z, 0 < pbwd z)
    {x y : X} (hxy : pfwd x * pbwd x < pfwd y * pbwd y) {lam : ℝ} (hlam : 1 < lam) :
    dbciOperator pfwd pbwd y / dbciOperator pfwd pbwd x <
      expFamilyWeight pfwd pbwd lam y / expFamilyWeight pfwd pbwd lam x := by
  simpa only [expFamilyWeight_one] using expFamilyWeight_div_lt_div_of_lt hfwd hbwd hxy hlam

end Interpretation

section Witnesses

/-- Non-vacuity witness on `Fin 3`: there exist strictly positive probability distributions
`pfwd`, `pbwd` with non-constant `logOverlapStat` and an interior moment `m` for which
`maxEnt_interior_unique` selects `lam = 1` (`W* = dbciOperator pfwd pbwd`) and strictly exceeds the
entropy of a distinct boundary feasible distribution sharing the same moment `m`. -/
theorem exists_maxEnt_fin_three_interior_witness :
    ∃ (pfwd pbwd W' : Fin 3 → ℝ) (m : ℝ),
      IsProbDist pfwd ∧ IsProbDist pbwd ∧
      (∀ x, 0 < pfwd x) ∧ (∀ x, 0 < pbwd x) ∧
      (∃ x y, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y) ∧
      m ∈ interior (convexHull ℝ (Set.range (logOverlapStat pfwd pbwd))) ∧
      expFamilyMoment pfwd pbwd 1 = m ∧
      IsProbDist W' ∧
      (∑ x : Fin 3, W' x * logOverlapStat pfwd pbwd x = m) ∧
      W' ≠ dbciOperator pfwd pbwd ∧
      shannonEntropyDist W' < shannonEntropyDist (dbciOperator pfwd pbwd) := by
  let pfwd : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let pbwd : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  let W' : Fin 3 → ℝ := ![4 / 7, 0, 3 / 7]
  let m : ℝ := expFamilyMoment pfwd pbwd 1
  have hfwd_pos : ∀ x, 0 < pfwd x := fun x ↦ by fin_cases x <;> norm_num [pfwd]
  have hbwd_pos : ∀ x, 0 < pbwd x := fun x ↦ by fin_cases x <;> norm_num [pbwd]
  have hfwd : IsProbDist pfwd := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hfwd_pos x).le, by norm_num [pfwd]⟩
  have hbwd : IsProbDist pbwd := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hbwd_pos x).le, by norm_num [pbwd]⟩
  have hnc : ∃ x y : Fin 3, logOverlapStat pfwd pbwd x ≠ logOverlapStat pfwd pbwd y := by
    refine ⟨0, 2, ?_⟩
    rw [logOverlapStat_eq_log_mul (hfwd_pos 0) (hbwd_pos 0),
      logOverlapStat_eq_log_mul (hfwd_pos 2) (hbwd_pos 2)]
    have hlt : pfwd 0 * pbwd 0 < pfwd 2 * pbwd 2 := by norm_num [pfwd, pbwd]
    exact (Real.log_lt_log (mul_pos (hfwd_pos 0) (hbwd_pos 0)) hlt).ne
  have hm : m ∈ interior (convexHull ℝ (Set.range (logOverlapStat pfwd pbwd))) :=
    (bijOn_expFamilyMoment hfwd_pos hbwd_pos hnc).mapsTo (Set.mem_univ 1)
  have hW' : IsProbDist W' := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun x ↦ by fin_cases x <;> norm_num [W'], by norm_num [W']⟩
  have hdbci_vals : dbciOperator pfwd pbwd 0 = 2 / 7 ∧
      dbciOperator pfwd pbwd 1 = 2 / 7 ∧ dbciOperator pfwd pbwd 2 = 3 / 7 := by
    simp only [dbciOperator_apply, Fin.sum_univ_three]
    refine ⟨by norm_num [pfwd, pbwd], by norm_num [pfwd, pbwd], by norm_num [pfwd, pbwd]⟩
  have hg01 : logOverlapStat pfwd pbwd 0 = logOverlapStat pfwd pbwd 1 := by
    rw [logOverlapStat_eq_log_mul (hfwd_pos 0) (hbwd_pos 0),
      logOverlapStat_eq_log_mul (hfwd_pos 1) (hbwd_pos 1)]
    norm_num [pfwd, pbwd]
  have hW'_mom : ∑ x : Fin 3, W' x * logOverlapStat pfwd pbwd x = m := by
    dsimp only [m]
    rw [expFamilyMoment_def, expFamilyWeight_one, Fin.sum_univ_three, Fin.sum_univ_three,
      hdbci_vals.1, hdbci_vals.2.1, hdbci_vals.2.2, hg01]
    norm_num [W']
    ring
  have hne : W' ≠ dbciOperator pfwd pbwd := by
    intro h
    have h1 := congr_fun h 1
    rw [hdbci_vals.2.1] at h1
    norm_num [W'] at h1
  obtain ⟨lam, _, huniq, _, _, hopt⟩ := maxEnt_interior_unique hfwd_pos hbwd_pos hnc hm
  have hlam1 : lam = 1 := (huniq 1 rfl).symm
  subst hlam1
  obtain ⟨hle, heq_iff⟩ := hopt W' hW' hW'_mom
  rw [expFamilyWeight_one] at hle heq_iff
  have hlt : shannonEntropyDist W' < shannonEntropyDist (dbciOperator pfwd pbwd) :=
    lt_of_le_of_ne hle (fun heq ↦ hne (heq_iff.1 heq))
  exact ⟨pfwd, pbwd, W', m, hfwd, hbwd, hfwd_pos, hbwd_pos, hnc, hm, rfl, hW', hW'_mom, hne, hlt⟩

end Witnesses

end Papers.arxiv_2609_27120
