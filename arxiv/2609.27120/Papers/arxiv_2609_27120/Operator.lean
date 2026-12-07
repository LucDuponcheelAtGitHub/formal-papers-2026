module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# The Dual Boundary Condition Inference (DBCI) Operator

This module formalizes the finite-outcome Dual Boundary Condition Inference (DBCI) operator, its
exponential-family and Bayesian-update generalizations, well-definedness on overlapping supports,
rescaling and neutral-boundary properties, scope against double-counting priors in joint models,
and single-boundary Bayes and Boltzmann free-energy views.

## Main declarations

- `Papers.arxiv_2609_27120.normalizeWeight`: normalization $\mathcal{C}[w]$ of a real weight
  function $w : X \to \mathbb{R}$ on a finite outcome space $X$.
- `Papers.arxiv_2609_27120.uniformWeight`: uniform weight $x \mapsto |X|^{-1}$ on a finite
  type $X$, bridged to `PMF.uniformFintype`.
- `Papers.arxiv_2609_27120.dbciOperator`: the normalized pointwise product
  $p_{\mathrm{DBCI}}(x) = \frac{p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x)}{\sum_y
  p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)}$.
- `Papers.arxiv_2609_27120.expFamilyWeight`: equal-exponent family
  $W^*_\lambda[f, b] = \mathcal{C}[(fb)^\lambda]$.
- `Papers.arxiv_2609_27120.bayesianUpdate`: multiplicative update
  $U_L p = \mathcal{C}[Lp]$.
- `Papers.arxiv_2609_27120.totalEnergy`: Boltzmann total energy
  $E(x) = -\log p_{\mathrm{fwd}}(x) - \log p_{\mathrm{bwd}}(x)$.
- `Papers.arxiv_2609_27120.sum_mul_pos_iff_nonempty_inter_support`,
  `Papers.arxiv_2609_27120.dbciOperator_smul_left`,
  `Papers.arxiv_2609_27120.dbciOperator_uniform_right`,
  `Papers.arxiv_2609_27120.posterior_condIndep_eq_dbciOperator`,
  `Papers.arxiv_2609_27120.exists_posterior_double_count_ne`,
  `Papers.arxiv_2609_27120.dbciOperator_bayes_rule`,
  `Papers.arxiv_2609_27120.neg_log_dbciOperator_eq`,
  `Papers.arxiv_2609_27120.dbciOperator_eq_boltzmann`,
  `Papers.arxiv_2609_27120.dbciOperator_le_iff_totalEnergy_le`: structural properties and
  single-boundary limits.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`):
- Definition 1 (Section 2): `dbciOperator`,
  `dbciOperator_def`, `dbciOperator_apply`, `isProbDist_dbciOperator`, `dbciOperator_comm`.
- Remark 2: `sum_mul_pos_iff_nonempty_inter_support`,
  `dbciOperator_pos_of_pos`.
- Remark 3: `normalizeWeight_smul_pos`, `normalizeWeight_eq_iff_proportional`,
  `dbciOperator_smul_left`, `dbciOperator_smul_right`.
- Remark 4: `uniformWeight`, `dbciOperator_const_right`,
  `dbciOperator_uniform_right`, `dbciOperator_uniform_right_of_isProbDist`.
- Remark 5: `posterior_condIndep_eq_dbciOperator`,
  `posterior_prior_corrected_eq`, `exists_posterior_double_count_ne`.
- Section 6 operator definitions: `expFamilyWeight`, `bayesianUpdate`.
- Section 9 (Bayes' rule and Free-energy view): `dbciOperator_bayes_rule`,
  `totalEnergy`, `neg_log_dbciOperator_eq`, `dbciOperator_eq_boltzmann`,
  `dbciOperator_le_iff_totalEnergy_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators

section NormalizationAndUniform

variable {X : Type*}

/-- Normalization operator $\mathcal{C}[w](x) = w(x) / \sum_{y \in X} w(y)$ on a finite type
$X$. -/
@[expose]
def normalizeWeight [Fintype X] (w : X → ℝ) (x : X) : ℝ :=
  w x / ∑ y : X, w y

/-- Definitional unfolding of `normalizeWeight`. -/
lemma normalizeWeight_def [Fintype X] (w : X → ℝ) :
    normalizeWeight w = fun x ↦ w x / ∑ y : X, w y :=
  rfl

/-- Pointwise evaluation of `normalizeWeight`. -/
@[simp, grind =]
lemma normalizeWeight_apply [Fintype X] (w : X → ℝ) (x : X) :
    normalizeWeight w x = w x / ∑ y : X, w y :=
  rfl

/-- Normalization preserves nonnegativity when `w` is pointwise nonnegative. -/
lemma normalizeWeight_nonneg [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    0 ≤ normalizeWeight w x :=
  div_nonneg (hw x) (Finset.sum_nonneg fun y _ ↦ hw y)

/-- Normalization yields strictly positive weights when `w` is strictly positive everywhere. -/
lemma normalizeWeight_pos [Fintype X] [Nonempty X] {w : X → ℝ} (hw : ∀ x, 0 < w x) (x : X) :
    0 < normalizeWeight w x :=
  div_pos (hw x) (Finset.sum_pos (fun y _ ↦ hw y) Finset.univ_nonempty)

/-- The coordinates of `normalizeWeight w` sum to $1$ whenever $\sum_y w(y) \ne 0$. -/
lemma sum_normalizeWeight [Fintype X] {w : X → ℝ} (hsum : ∑ y : X, w y ≠ 0) :
    ∑ x : X, normalizeWeight w x = 1 := by
  simp_rw [normalizeWeight_apply, ← Finset.sum_div]
  exact div_self hsum

/-- A nonnegative weight function with strictly positive total mass normalizes to a probability
distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_normalizeWeight [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : 0 < ∑ y : X, w y) : IsProbDist (normalizeWeight w) :=
  isProbDist_iff.mpr ⟨normalizeWeight_nonneg hw, sum_normalizeWeight hsum.ne'⟩

/-- Rescaling a weight function by any nonzero scalar leaves `normalizeWeight` unchanged. -/
lemma normalizeWeight_smul [Fintype X] {c : ℝ} (hc : c ≠ 0) (w : X → ℝ) :
    normalizeWeight (fun x ↦ c * w x) = normalizeWeight w := by
  ext x
  simp_rw [normalizeWeight_apply, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Rescaling a weight function by a strictly positive scalar leaves `normalizeWeight` unchanged. -/
lemma normalizeWeight_smul_pos [Fintype X] {c : ℝ} (hc : 0 < c) (w : X → ℝ) :
    normalizeWeight (fun x ↦ c * w x) = normalizeWeight w :=
  normalizeWeight_smul hc.ne' w

/-- A probability distribution is fixed by `normalizeWeight`. -/
lemma normalizeWeight_eq_of_isProbDist [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    normalizeWeight p = p := by
  ext x
  simp [normalizeWeight_apply, hp.sum_eq_one]

/-- Normalization is idempotent for every weight function on a finite type. -/
@[simp]
lemma normalizeWeight_idem [Fintype X] (w : X → ℝ) :
    normalizeWeight (normalizeWeight w) = normalizeWeight w := by
  by_cases hsum : ∑ y : X, w y = 0
  · ext x
    simp [normalizeWeight_apply, hsum]
  · ext x
    rw [normalizeWeight_apply, sum_normalizeWeight hsum, div_one, normalizeWeight_apply]

/-- Two nonnegative weights with strictly positive sums have the same normalization if and only if
they differ by a positive scalar factor. -/
theorem normalizeWeight_eq_iff_proportional [Fintype X] {w₁ w₂ : X → ℝ}
    (hsum₁ : 0 < ∑ y : X, w₁ y) (hsum₂ : 0 < ∑ y : X, w₂ y) :
    normalizeWeight w₁ = normalizeWeight w₂ ↔ ∃ c > 0, ∀ x, w₁ x = c * w₂ x := by
  refine ⟨fun h ↦ ⟨(∑ y, w₁ y) / (∑ y, w₂ y), div_pos hsum₁ hsum₂, fun x ↦ ?_⟩, ?_⟩
  · have hx := congr_fun h x
    rw [normalizeWeight_apply, normalizeWeight_apply, div_eq_div_iff hsum₁.ne' hsum₂.ne'] at hx
    rw [div_mul_eq_mul_div, eq_div_iff hsum₂.ne', mul_comm (∑ y, w₁ y)]
    exact hx
  · rintro ⟨c, hc, hprop⟩
    have hfun : w₁ = fun x ↦ c * w₂ x := funext hprop
    rw [hfun, normalizeWeight_smul_pos hc]

/-- The uniform weight $u(x) = |X|^{-1}$ on a finite type $X$. -/
@[expose]
def uniformWeight (X : Type*) [Fintype X] (_ : X) : ℝ :=
  (Fintype.card X : ℝ)⁻¹

/-- Definitional unfolding of `uniformWeight`. -/
lemma uniformWeight_def (X : Type*) [Fintype X] :
    uniformWeight X = fun _ ↦ (Fintype.card X : ℝ)⁻¹ :=
  rfl

/-- Pointwise evaluation of `uniformWeight`. -/
@[simp, grind =]
lemma uniformWeight_apply [Fintype X] (x : X) :
    uniformWeight X x = (Fintype.card X : ℝ)⁻¹ :=
  rfl

/-- On a finite nonempty type, `uniformWeight` is strictly positive everywhere. -/
lemma uniformWeight_pos [Fintype X] [Nonempty X] (x : X) : 0 < uniformWeight X x := by
  rw [uniformWeight_apply, inv_pos, Nat.cast_pos]
  exact Fintype.card_pos

/-- Every coordinate of `uniformWeight` is nonnegative. -/
lemma uniformWeight_nonneg [Fintype X] (x : X) : 0 ≤ uniformWeight X x := by
  rw [uniformWeight_apply, inv_nonneg]
  exact Nat.cast_nonneg _

/-- On a finite nonempty type, `uniformWeight` sums to $1$. -/
lemma sum_uniformWeight [Fintype X] [Nonempty X] : ∑ x : X, uniformWeight X x = 1 := by
  rw [Finset.sum_congr rfl fun x _ ↦ uniformWeight_apply x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- On a finite nonempty type, `uniformWeight` is a probability distribution. -/
theorem isProbDist_uniformWeight (X : Type*) [Fintype X] [Nonempty X] :
    IsProbDist (uniformWeight X) :=
  isProbDist_iff.mpr ⟨uniformWeight_nonneg, sum_uniformWeight⟩

/-- Any nonzero constant weight normalizes to `uniformWeight` on a finite type. -/
lemma normalizeWeight_const [Fintype X] {c : ℝ} (hc : c ≠ 0) :
    normalizeWeight (fun _ : X ↦ c) = uniformWeight X := by
  ext x
  rw [normalizeWeight_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card X : ℝ) c, div_mul_cancel_left₀ hc, uniformWeight_apply]

/-- `uniformWeight` agrees pointwise with `PMF.uniformFintype` after `PMF.toProbDist`. -/
theorem uniformFintype_toProbDist [Fintype X] [Nonempty X] :
    (PMF.uniformFintype X).toProbDist = uniformWeight X := by
  ext x
  rw [PMF.toProbDist_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    uniformWeight_apply]

end NormalizationAndUniform

section DBCIOperator

variable {X : Type*}

/-- The Dual Boundary Condition Inference (DBCI) operator combining two boundary weights
$p_{\mathrm{fwd}}, p_{\mathrm{bwd}} : X \to \mathbb{R}$ by pointwise multiplication and
normalization: $p_{\mathrm{DBCI}}(x) = p_{\mathrm{fwd}}(x) p_{\mathrm{bwd}}(x) /
\sum_{y \in X} p_{\mathrm{fwd}}(y) p_{\mathrm{bwd}}(y)$. -/
@[expose]
def dbciOperator [Fintype X] (pfwd pbwd : X → ℝ) (x : X) : ℝ :=
  pfwd x * pbwd x / ∑ y : X, pfwd y * pbwd y

/-- Definitional unfolding of `dbciOperator`. -/
lemma dbciOperator_def [Fintype X] (pfwd pbwd : X → ℝ) :
    dbciOperator pfwd pbwd = fun x ↦ pfwd x * pbwd x / ∑ y : X, pfwd y * pbwd y :=
  rfl

/-- Pointwise evaluation of `dbciOperator`. -/
@[simp, grind =]
lemma dbciOperator_apply [Fintype X] (pfwd pbwd : X → ℝ) (x : X) :
    dbciOperator pfwd pbwd x = pfwd x * pbwd x / ∑ y : X, pfwd y * pbwd y :=
  rfl

/-- `dbciOperator` is the normalization of the pointwise product of the two boundary weights. -/
lemma dbciOperator_eq_normalizeWeight [Fintype X] (pfwd pbwd : X → ℝ) :
    dbciOperator pfwd pbwd = normalizeWeight (fun x ↦ pfwd x * pbwd x) :=
  rfl

/-- The DBCI operator is symmetric under exchange of the forward and backward boundary weights. -/
theorem dbciOperator_comm [Fintype X] (pfwd pbwd : X → ℝ) :
    dbciOperator pfwd pbwd = dbciOperator pbwd pfwd := by
  ext x
  simp only [dbciOperator_apply, mul_comm]

/-- For nonnegative boundary weights, `dbciOperator pfwd pbwd` is pointwise nonnegative. -/
lemma dbciOperator_nonneg [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 ≤ pfwd x) (hbwd : ∀ x, 0 ≤ pbwd x) (x : X) :
    0 ≤ dbciOperator pfwd pbwd x :=
  normalizeWeight_nonneg (fun y ↦ mul_nonneg (hfwd y) (hbwd y)) x

/-- When the partition function $Z = \sum_y p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)$ is nonzero,
`dbciOperator pfwd pbwd` sums to $1$. -/
lemma sum_dbciOperator_eq_one [Fintype X] {pfwd pbwd : X → ℝ}
    (hZ : ∑ y : X, pfwd y * pbwd y ≠ 0) :
    ∑ x : X, dbciOperator pfwd pbwd x = 1 :=
  sum_normalizeWeight hZ

/-- On nonnegative boundary weights with positive partition function $Z > 0$, `dbciOperator` yields
a probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_dbciOperator [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 ≤ pfwd x) (hbwd : ∀ x, 0 ≤ pbwd x) (hZ : 0 < ∑ y : X, pfwd y * pbwd y) :
    IsProbDist (dbciOperator pfwd pbwd) :=
  isProbDist_normalizeWeight (fun y ↦ mul_nonneg (hfwd y) (hbwd y)) hZ

/-- On strictly positive boundary weights over a finite nonempty space, `dbciOperator` is
strictly positive everywhere. -/
lemma dbciOperator_pos_of_pos [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (x : X) :
    0 < dbciOperator pfwd pbwd x :=
  normalizeWeight_pos (fun y ↦ mul_pos (hfwd y) (hbwd y)) x

/-- For nonnegative boundary weights on a finite space, strict positivity of the normalizing sum
$Z = \sum_{x \in X} p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x)$ is equivalent to nonemptiness of the
intersection of their supports. -/
theorem sum_mul_pos_iff_nonempty_inter_support [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 ≤ pfwd x) (hbwd : ∀ x, 0 ≤ pbwd x) :
    0 < ∑ x : X, pfwd x * pbwd x ↔ (Function.support pfwd ∩ Function.support pbwd).Nonempty := by
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ ↦ mul_nonneg (hfwd x) (hbwd x))]
  refine ⟨fun ⟨x, _, hpos⟩ ↦ ⟨x, fun h0 ↦ by simp [h0] at hpos, fun h0 ↦ by simp [h0] at hpos⟩,
    fun ⟨x, hfx, hbx⟩ ↦ ⟨x, Finset.mem_univ x, mul_pos (lt_of_le_of_ne (hfwd x) (Ne.symm hfx))
      (lt_of_le_of_ne (hbwd x) (Ne.symm hbx))⟩⟩

/-- Multiplying the forward boundary by any nonzero scalar leaves `dbciOperator` invariant. -/
theorem dbciOperator_smul_left [Fintype X] {c : ℝ} (hc : c ≠ 0) (pfwd pbwd : X → ℝ) :
    dbciOperator (fun x ↦ c * pfwd x) pbwd = dbciOperator pfwd pbwd := by
  simpa only [dbciOperator_eq_normalizeWeight, mul_assoc] using
    normalizeWeight_smul hc (fun x ↦ pfwd x * pbwd x)

/-- Multiplying the backward boundary by any nonzero scalar leaves `dbciOperator` invariant. -/
theorem dbciOperator_smul_right [Fintype X] {c : ℝ} (hc : c ≠ 0) (pfwd pbwd : X → ℝ) :
    dbciOperator pfwd (fun x ↦ c * pbwd x) = dbciOperator pfwd pbwd := by
  rw [dbciOperator_comm, dbciOperator_smul_left hc, dbciOperator_comm]

/-- Any nonzero constant backward boundary reduces `dbciOperator` to `normalizeWeight pfwd`. -/
theorem dbciOperator_const_right [Fintype X] {c : ℝ} (hc : c ≠ 0) (pfwd : X → ℝ) :
    dbciOperator pfwd (fun _ ↦ c) = normalizeWeight pfwd := by
  ext x
  rw [dbciOperator_apply, normalizeWeight_apply]
  simp_rw [← Finset.sum_mul]
  exact mul_div_mul_right _ _ hc

/-- A uniform backward boundary leaves the forward boundary unchanged up to normalization. -/
theorem dbciOperator_uniform_right [Fintype X] [Nonempty X] (pfwd : X → ℝ) :
    dbciOperator pfwd (uniformWeight X) = normalizeWeight pfwd :=
  dbciOperator_const_right (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) pfwd

/-- Combining a normalized forward distribution with a uniform backward boundary returns the forward
distribution unchanged. -/
theorem dbciOperator_uniform_right_of_isProbDist [Fintype X] {pfwd : X → ℝ}
    (hp : IsProbDist pfwd) :
    dbciOperator pfwd (uniformWeight X) = pfwd := by
  have : Nonempty X := hp.nonempty
  rw [dbciOperator_uniform_right, normalizeWeight_eq_of_isProbDist hp]

/-- Under conditional independence of two observations $y_1, y_2$ given $x$, combining the first
posterior with the second likelihood via `dbciOperator` recovers the exact joint posterior without
double-counting the prior. -/
theorem posterior_condIndep_eq_dbciOperator [Fintype X] (prior lik₁ lik₂ : X → ℝ)
    (hsum₁ : ∑ y : X, prior y * lik₁ y ≠ 0) :
    dbciOperator (normalizeWeight (fun x ↦ prior x * lik₁ x)) lik₂ =
      normalizeWeight (fun x ↦ prior x * lik₁ x * lik₂ x) := by
  ext x
  simp_rw [dbciOperator_apply, normalizeWeight_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp

/-- Multiplying two posteriors sharing a prior `prior` with prior division $b(x) = p(x \mid y_2) /
\pi(x)$ recovers the exact conditionally independent joint posterior whenever `prior` is nonzero on
$X$. -/
theorem posterior_prior_corrected_eq [Fintype X] {prior lik₁ lik₂ : X → ℝ}
    (hprior : ∀ x, prior x ≠ 0) (hsum₁ : ∑ y : X, prior y * lik₁ y ≠ 0)
    (hsum₂ : ∑ y : X, prior y * lik₂ y ≠ 0) :
    dbciOperator (normalizeWeight (fun x ↦ prior x * lik₁ x))
        (fun x ↦ normalizeWeight (fun y ↦ prior y * lik₂ y) x / prior x) =
      normalizeWeight (fun x ↦ prior x * lik₁ x * lik₂ x) := by
  have hclean : ∀ x, normalizeWeight (fun y ↦ prior y * lik₂ y) x / prior x =
      (∑ y : X, prior y * lik₂ y)⁻¹ * lik₂ x := fun x ↦ by
    rw [normalizeWeight_apply, div_div, mul_comm _ (prior x), ← div_div,
      mul_div_cancel_left₀ _ (hprior x), div_eq_inv_mul]
  simp_rw [hclean]
  rw [dbciOperator_smul_right (inv_ne_zero hsum₂),
    posterior_condIndep_eq_dbciOperator prior lik₁ lik₂ hsum₁]

/-- Multiplying two single-observation posteriors directly via `dbciOperator` generally disagrees
with the true joint posterior under conditional independence when the shared prior is
non-uniform. -/
theorem exists_posterior_double_count_ne :
    ∃ (prior lik₁ lik₂ : Fin 2 → ℝ),
      IsProbDist prior ∧ (∀ x, 0 < prior x) ∧ (∀ x, 0 < lik₁ x) ∧ (∀ x, 0 < lik₂ x) ∧
        dbciOperator (normalizeWeight (fun x ↦ prior x * lik₁ x))
            (normalizeWeight (fun x ↦ prior x * lik₂ x)) ≠
          normalizeWeight (fun x ↦ prior x * lik₁ x * lik₂ x) := by
  let prior : Fin 2 → ℝ := binaryPrior (3 / 4)
  let lik₁ : Fin 2 → ℝ := fun _ ↦ 1
  let lik₂ : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨prior, lik₁, lik₂, isProbDist_binaryPrior (by norm_num) (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num [prior], fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  simp [dbciOperator_apply, normalizeWeight_apply, Fin.sum_univ_two, prior, lik₁, lik₂] at h0
  norm_num at h0

end DBCIOperator

section FamilyAndUpdates

variable {X : Type*}

/-- Equal-exponent log-linear combination $W^*_\lambda[f, b] = \mathcal{C}[(f b)^\lambda]$ on
finite outcome weights. -/
@[expose]
def expFamilyWeight [Fintype X] (f b : X → ℝ) (lam : ℝ) : X → ℝ :=
  normalizeWeight (fun x ↦ (f x * b x) ^ lam)

/-- Definitional unfolding of `expFamilyWeight`. -/
lemma expFamilyWeight_def [Fintype X] (f b : X → ℝ) (lam : ℝ) :
    expFamilyWeight f b lam = normalizeWeight (fun x ↦ (f x * b x) ^ lam) :=
  rfl

/-- Pointwise evaluation of `expFamilyWeight`. -/
@[simp, grind =]
lemma expFamilyWeight_apply [Fintype X] (f b : X → ℝ) (lam : ℝ) (x : X) :
    expFamilyWeight f b lam x = (f x * b x) ^ lam / ∑ y : X, (f y * b y) ^ lam :=
  rfl

/-- At $\lambda = 1$, `expFamilyWeight f b 1` reduces to `dbciOperator f b`. -/
@[simp]
lemma expFamilyWeight_one [Fintype X] (f b : X → ℝ) :
    expFamilyWeight f b 1 = dbciOperator f b := by
  ext x
  simp [expFamilyWeight_apply, dbciOperator_apply]

/-- At $\lambda = 0$, `expFamilyWeight f b 0` reduces to `uniformWeight X` on any finite type. -/
@[simp]
lemma expFamilyWeight_zero [Fintype X] (f b : X → ℝ) :
    expFamilyWeight f b 0 = uniformWeight X := by
  ext x
  simp [expFamilyWeight_apply, uniformWeight_apply]

/-- `expFamilyWeight` is symmetric in its two weight arguments. -/
lemma expFamilyWeight_comm [Fintype X] (f b : X → ℝ) (lam : ℝ) :
    expFamilyWeight f b lam = expFamilyWeight b f lam := by
  ext x
  simp only [expFamilyWeight_apply, mul_comm]

/-- For strictly positive boundary weights on a finite nonempty type, `expFamilyWeight f b lam` is
strictly positive everywhere. -/
lemma expFamilyWeight_pos [Fintype X] [Nonempty X] {f b : X → ℝ}
    (hf : ∀ x, 0 < f x) (hb : ∀ x, 0 < b x) (lam : ℝ) (x : X) :
    0 < expFamilyWeight f b lam x :=
  normalizeWeight_pos (fun y ↦ Real.rpow_pos_of_pos (mul_pos (hf y) (hb y)) lam) x

/-- On nonnegative boundary weights with a strictly positive normalizing sum, `expFamilyWeight`
defines a probability distribution. -/
theorem isProbDist_expFamilyWeight [Fintype X] {f b : X → ℝ} {lam : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, 0 ≤ b x)
    (hZ : 0 < ∑ y : X, (f y * b y) ^ lam) :
    IsProbDist (expFamilyWeight f b lam) :=
  isProbDist_normalizeWeight (fun y ↦ Real.rpow_nonneg (mul_nonneg (hf y) (hb y)) lam) hZ

/-- Multiplicative updating map $U_L p = \mathcal{C}[L p]$ by a positive weight $L$ followed by
normalization. -/
@[expose]
def bayesianUpdate [Fintype X] (L p : X → ℝ) : X → ℝ :=
  normalizeWeight (fun x ↦ L x * p x)

/-- Definitional unfolding of `bayesianUpdate`. -/
lemma bayesianUpdate_def [Fintype X] (L p : X → ℝ) :
    bayesianUpdate L p = normalizeWeight (fun x ↦ L x * p x) :=
  rfl

/-- Pointwise evaluation of `bayesianUpdate`. -/
@[simp, grind =]
lemma bayesianUpdate_apply [Fintype X] (L p : X → ℝ) (x : X) :
    bayesianUpdate L p x = L x * p x / ∑ y : X, L y * p y :=
  rfl

/-- `bayesianUpdate L p` coincides with `dbciOperator L p`. -/
lemma bayesianUpdate_eq_dbciOperator [Fintype X] (L p : X → ℝ) :
    bayesianUpdate L p = dbciOperator L p :=
  rfl

/-- On nonnegative weights with positive overlap, `bayesianUpdate` produces a probability
distribution. -/
theorem isProbDist_bayesianUpdate [Fintype X] {L p : X → ℝ}
    (hL : ∀ x, 0 ≤ L x) (hp : ∀ x, 0 ≤ p x) (hZ : 0 < ∑ y : X, L y * p y) :
    IsProbDist (bayesianUpdate L p) :=
  isProbDist_normalizeWeight (fun y ↦ mul_nonneg (hL y) (hp y)) hZ

end FamilyAndUpdates

section SingleBoundaryLimits

variable {X : Type*}

/-- Reading $p_{\mathrm{bwd}}$ as a prior $\pi$ and $p_{\mathrm{fwd}}$ as proportional to a
likelihood $L(x) = p(y \mid x)$ identifies `dbciOperator pfwd pbwd` with Bayes' rule
$\pi(x \mid y) = \mathcal{C}[L \pi](x)$. -/
theorem dbciOperator_bayes_rule [Fintype X] {pfwd pbwd lik prior : X → ℝ}
    (hbwd : pbwd = prior) {c : ℝ} (hc : c ≠ 0) (hfwd : pfwd = fun x ↦ c * lik x) :
    dbciOperator pfwd pbwd = bayesianUpdate lik prior := by
  rw [hfwd, hbwd]
  exact dbciOperator_smul_left hc lik prior

/-- Total Boltzmann energy $E(x) = -\log p_{\mathrm{fwd}}(x) - \log p_{\mathrm{bwd}}(x)$
associated with strictly positive boundary weights. -/
@[expose]
def totalEnergy (pfwd pbwd : X → ℝ) (x : X) : ℝ :=
  -Real.log (pfwd x) - Real.log (pbwd x)

/-- Definitional unfolding of `totalEnergy`. -/
lemma totalEnergy_def (pfwd pbwd : X → ℝ) :
    totalEnergy pfwd pbwd = fun x ↦ -Real.log (pfwd x) - Real.log (pbwd x) :=
  rfl

/-- Pointwise evaluation of `totalEnergy`. -/
@[simp, grind =]
lemma totalEnergy_apply (pfwd pbwd : X → ℝ) (x : X) :
    totalEnergy pfwd pbwd x = -Real.log (pfwd x) - Real.log (pbwd x) :=
  rfl

/-- Free-energy logarithmic identity: on strictly positive weights over a finite nonempty space,
$-\log p_{\mathrm{DBCI}}(x) =
[-\log p_{\mathrm{fwd}}(x)] + [-\log p_{\mathrm{bwd}}(x)] + \log Z$. -/
theorem neg_log_dbciOperator_eq [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (x : X) :
    -Real.log (dbciOperator pfwd pbwd x) =
      (-Real.log (pfwd x)) + (-Real.log (pbwd x)) + Real.log (∑ y : X, pfwd y * pbwd y) := by
  have hZ : 0 < ∑ y : X, pfwd y * pbwd y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hfwd y) (hbwd y)) Finset.univ_nonempty
  rw [dbciOperator_apply, Real.log_div (mul_pos (hfwd x) (hbwd x)).ne' hZ.ne',
    Real.log_mul (hfwd x).ne' (hbwd x).ne']
  ring

/-- Boltzmann distribution form: on strictly positive boundary weights, `dbciOperator pfwd pbwd`
equals $e^{-E(x)} / \sum_y e^{-E(y)}$ with total energy $E = \mathrm{totalEnergy}(p_{\mathrm{fwd}},
p_{\mathrm{bwd}})$. -/
theorem dbciOperator_eq_boltzmann [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (x : X) :
    dbciOperator pfwd pbwd x =
      Real.exp (-totalEnergy pfwd pbwd x) / ∑ y : X, Real.exp (-totalEnergy pfwd pbwd y) := by
  have hexp : ∀ y : X, Real.exp (-totalEnergy pfwd pbwd y) = pfwd y * pbwd y := fun y ↦ by
    rw [totalEnergy_apply, show -(-Real.log (pfwd y) - Real.log (pbwd y)) =
        Real.log (pfwd y) + Real.log (pbwd y) by ring, Real.exp_add, Real.exp_log (hfwd y),
      Real.exp_log (hbwd y)]
  simp_rw [hexp, dbciOperator_apply]

/-- Under strictly positive boundary weights on a finite nonempty space, outcome $x$ has at least
as much DBCI probability as $y$ if and only if $x$ has at most as much total energy as $y$. -/
theorem dbciOperator_le_iff_totalEnergy_le [Fintype X] [Nonempty X] {pfwd pbwd : X → ℝ}
    (hfwd : ∀ x, 0 < pfwd x) (hbwd : ∀ x, 0 < pbwd x) (x y : X) :
    dbciOperator pfwd pbwd y ≤ dbciOperator pfwd pbwd x ↔
      totalEnergy pfwd pbwd x ≤ totalEnergy pfwd pbwd y := by
  have hZ : 0 < ∑ z : X, pfwd z * pbwd z :=
    Finset.sum_pos (fun z _ ↦ mul_pos (hfwd z) (hbwd z)) Finset.univ_nonempty
  rw [dbciOperator_apply, dbciOperator_apply, div_le_div_iff_of_pos_right hZ,
    ← Real.log_le_log_iff (mul_pos (hfwd y) (hbwd y)) (mul_pos (hfwd x) (hbwd x)),
    Real.log_mul (hfwd y).ne' (hbwd y).ne', Real.log_mul (hfwd x).ne' (hbwd x).ne',
    totalEnergy_apply, totalEnergy_apply]
  constructor <;> intro h <;> linarith

end SingleBoundaryLimits

section Witnesses

/-- Joint non-vacuity and non-tautology witness on `Fin 3`: there exist strictly positive boundary
weights whose DBCI distribution is strictly nontrivial and differs from the forward boundary. -/
theorem exists_dbciOperator_nontrivial_pos_and_differs :
    ∃ (pfwd pbwd : Fin 3 → ℝ),
      IsProbDist pfwd ∧ IsProbDist pbwd ∧
        (∀ x, 0 < pfwd x) ∧ (∀ x, 0 < pbwd x) ∧
        IsProbDist (dbciOperator pfwd pbwd) ∧ dbciOperator pfwd pbwd ≠ pfwd := by
  let pfwd : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let pbwd : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  have hfwd_pos : ∀ x, 0 < pfwd x := fun x ↦ by fin_cases x <;> norm_num [pfwd]
  have hbwd_pos : ∀ x, 0 < pbwd x := fun x ↦ by fin_cases x <;> norm_num [pbwd]
  have hfwd : IsProbDist pfwd := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hfwd_pos x).le, by norm_num [pfwd]⟩
  have hbwd : IsProbDist pbwd := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hbwd_pos x).le, by norm_num [pbwd]⟩
  have hZ : 0 < ∑ y : Fin 3, pfwd y * pbwd y :=
    Finset.sum_pos (fun y _ ↦ mul_pos (hfwd_pos y) (hbwd_pos y)) Finset.univ_nonempty
  refine ⟨pfwd, pbwd, hfwd, hbwd, hfwd_pos, hbwd_pos,
    isProbDist_dbciOperator (fun x ↦ (hfwd_pos x).le) (fun x ↦ (hbwd_pos x).le) hZ, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  simp only [dbciOperator_apply, Fin.sum_univ_three] at h0
  norm_num [pfwd, pbwd] at h0

end Witnesses

end Papers.arxiv_2609_27120
