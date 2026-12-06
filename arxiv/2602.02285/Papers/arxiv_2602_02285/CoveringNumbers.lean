module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02285.Dudley
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Covering Numbers of Euclidean Balls and $\ell_1$-Convex Hulls via Maurey's Empirical Method

Volumetric covering number bounds for Euclidean $\ell_2$-balls and Maurey's probabilistic
empirical method for covering the $\ell_1$-convex hull image under column-normalized design
matrices, together with the induced covering number bound for the $\ell_1$-ball in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2602_02285.euclideanBall`,
  `Papers.arxiv_2602_02285.euclideanBall_totallyBounded`,
  `Papers.arxiv_2602_02285.coveringNumber_euclideanBall_le`: closed Euclidean $\ell_2$-ball of
  radius $R$ on `EuclideanSpace ℝ ι`, total boundedness, and the volumetric covering bound
  $N(\varepsilon, \mathcal{B}_2^\iota(R), \|\cdot\|_2) \le (1 + 2R/\varepsilon)^{|\iota|}$.
- `Papers.arxiv_2602_02285.l1norm`, `Papers.arxiv_2602_02285.l1Ball`,
  `Papers.arxiv_2602_02285.EmpiricalSpace`, `Papers.arxiv_2602_02285.columnNormBound`,
  `Papers.arxiv_2602_02285.l1BallImage`: $\ell_1$-norm and $\ell_1$-ball on
  `EuclideanSpace ℝ (Fin d)`, empirical response space $\mathbb{R}^n$ with Euclidean $\ell_2$
  metric, column-wise design normalization, and the normalized $\ell_1$-convex hull image.
- `Papers.arxiv_2602_02285.l1BallImage_coveringNumber_le`,
  `Papers.arxiv_2602_02285.coveringNumber_l1Ball_le`: Maurey's empirical covering bound
  $N(\varepsilon, \mathrm{absconv}_1(X/\sqrt{n}; R), \|\cdot\|_2) \le
  (2d + 1)^{\lceil R^2/\varepsilon^2 \rceil}$ and the specialized $\ell_1$-ball covering bound.

## Source correspondence

Corresponds to `main/pathway.tex`, `app/maurey.tex`, and `app/docs.tex`:
- `\label{lem:euclidean}`: `euclideanBall`, `euclideanBall_totallyBounded`,
  `coveringNumber_euclideanBall_le`.
- `\label{lem:cover-convex}` & `\label{app:maurey}`: `l1norm`, `l1Ball`, `EmpiricalSpace`,
  `columnNormBound`, `l1BallImage`, `l1BallImage_coveringNumber_le`.
- `\label{tab:list}`: `coveringNumber_euclideanBall_le`, `coveringNumber_l1Ball_le`,
  `l1BallImage_coveringNumber_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2602_02285

/-! ### 1. Contractive Image Lemma and Volumetric Covering of Euclidean Balls -/

/-- External covering numbers do not increase under a distance-nonincreasing map $f : A \to B$. -/
theorem coveringNumber_image_le_of_dist_le {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {f : A → B} (hf : ∀ x y : A, dist (f x) (f y) ≤ dist x y)
    (eps : ℝ) (s : Set A) :
    coveringNumber eps (f '' s) ≤ coveringNumber eps s := by
  classical
  refine le_sInf fun n hn ↦ ?_
  rcases hn with ⟨t, ht, rfl⟩
  have hnet : IsENet (t.image f) eps (f '' s) := by
    rw [isENet_iff]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzx⟩ := isENet_iff.mp ht z hz
    exact ⟨f x, Finset.mem_image_of_mem f hx, (hf z x).trans hzx⟩
  exact (coveringNumber_le_card hnet).trans (WithTop.coe_le_coe.mpr Finset.card_image_le)

/-- Closed Euclidean $\ell_2$-ball $\mathcal{B}_2^\iota(R)$ of radius $R$ centered at the origin in
`EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def euclideanBall {ι : Type*} [Fintype ι] (R : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  Metric.closedBall 0 R

/-- Definitional expansion of `euclideanBall`. -/
@[grind =] theorem euclideanBall_def {ι : Type*} [Fintype ι] (R : ℝ) :
    (euclideanBall R : Set (EuclideanSpace ℝ ι)) = Metric.closedBall 0 R := rfl

/-- Membership characterization for `euclideanBall`. -/
@[simp, grind =] theorem mem_euclideanBall_iff {ι : Type*} [Fintype ι] {R : ℝ}
    {x : EuclideanSpace ℝ ι} : x ∈ euclideanBall R ↔ ‖x‖ ≤ R := by
  simp [euclideanBall]

/-- Total boundedness of the closed Euclidean ball `euclideanBall R` in finite dimensions. -/
theorem euclideanBall_totallyBounded {ι : Type*} [Fintype ι] (R : ℝ) :
    TotallyBounded (euclideanBall R : Set (EuclideanSpace ℝ ι)) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).totallyBounded

/-- Volumetric covering number bound for the Euclidean ball: for $R \ge 0$
and $\varepsilon > 0$,
$N(\varepsilon, \mathcal{B}_2^\iota(R), \|\cdot\|_2) \le (1 + 2R/\varepsilon)^{|\iota|}$. -/
theorem coveringNumber_euclideanBall_le {ι : Type*} [Fintype ι]
    {R eps : ℝ} (hR : 0 ≤ R) (heps : 0 < eps) :
    ((coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι))).untop
      (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps
        (euclideanBall_totallyBounded R))) : ℝ) ≤
      (1 + 2 * R / eps) ^ Fintype.card ι := by
  let r_nn : ℝ≥0 := Real.toNNReal R
  let eps_nn : ℝ≥0 := Real.toNNReal eps
  have heps_ne : eps_nn ≠ 0 := (Real.toNNReal_pos.mpr heps).ne'
  have hr_coe : (r_nn : ℝ) = R := Real.coe_toNNReal R hR
  have heps_coe : (eps_nn : ℝ) = eps := Real.coe_toNNReal eps heps.le
  have hsub : (euclideanBall R : Set (EuclideanSpace ℝ ι)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ ι) r_nn := by
    rw [euclideanBall_def, hr_coe]
  obtain ⟨N, _, hcov, hcard⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall heps_ne hsub
  have hnet : IsENet N eps (euclideanBall R : Set (EuclideanSpace ℝ ι)) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (hcov.subset_iUnion_closedBall hy) with ⟨x, hx, hyx⟩
    rw [heps_coe] at hyx
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mp hx, hyx⟩
  have hcov_le : coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι)) ≤
      (N.card : WithTop ℕ) := coveringNumber_le_card hnet
  have huntop_le :
      (coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι))).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps
          (euclideanBall_totallyBounded R))) ≤ N.card :=
    (WithTop.untop_le_iff _).mpr hcov_le
  have hcast_le :
      (((coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι))).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps
          (euclideanBall_totallyBounded R))) : ℕ) : ℝ) ≤ (N.card : ℝ) := by
    exact_mod_cast huntop_le
  refine hcast_le.trans (hcard.trans_eq ?_)
  rw [hr_coe, heps_coe, finrank_euclideanSpace]

/-! ### 2. $\ell_1$-Norm, $\ell_1$-Ball, Empirical Space, and Column Normalization -/

/-- The $\ell_1$-norm $\|\theta\|_1 = \sum_{i=1}^d |\theta_i|$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def l1norm {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |θ i|

/-- Definitional expansion of `l1norm`. -/
@[grind =] theorem l1norm_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    l1norm θ = ∑ i : Fin d, |θ i| := rfl

/-- Nonnegativity of `l1norm`. -/
theorem l1norm_nonneg {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1norm θ :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (θ i)

/-- At the zero vector, `l1norm` vanishes. -/
@[simp] theorem l1norm_zero (d : ℕ) : l1norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1norm]

/-- `l1norm θ = 0` if and only if `θ = 0`. -/
theorem l1norm_eq_zero_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} :
    l1norm θ = 0 ↔ θ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (θ i)).mp h
  ext i
  exact abs_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Closed $\ell_1$-ball $\mathcal{B}_1^d(R) = \{\theta \in \mathbb{R}^d : \|\theta\|_1 \le R\}$. -/
@[expose] def l1Ball (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | l1norm θ ≤ R}

/-- Definitional expansion of `l1Ball`. -/
@[grind =] theorem l1Ball_def (d : ℕ) (R : ℝ) :
    l1Ball d R = {θ | l1norm θ ≤ R} := rfl

/-- Membership characterization for `l1Ball`. -/
@[simp, grind =] theorem mem_l1Ball_iff {d : ℕ} {R : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ l1Ball d R ↔ l1norm θ ≤ R := Iff.rfl

/-- Empirical response space $\mathbb{R}^n$ equipped with the Euclidean $\ell_2$ metric
$d(u, v) = \sqrt{\sum_{i=1}^n (u_i - v_i)^2}$. -/
@[expose] def EmpiricalSpace (n : ℕ) : Type :=
  Fin n → ℝ

/-- Pointwise additive commutative group structure on `EmpiricalSpace n`. -/
instance instAddCommGroupEmpiricalSpace (n : ℕ) : AddCommGroup (EmpiricalSpace n) :=
  inferInstanceAs (AddCommGroup (Fin n → ℝ))

/-- Pointwise real vector space structure on `EmpiricalSpace n`. -/
instance instModuleRealEmpiricalSpace (n : ℕ) : Module ℝ (EmpiricalSpace n) :=
  inferInstanceAs (Module ℝ (Fin n → ℝ))

/-- Function extensionality on `EmpiricalSpace n`. -/
@[ext] theorem EmpiricalSpace.ext {n : ℕ} {u v : EmpiricalSpace n} (h : ∀ i, u i = v i) :
    u = v :=
  funext h

/-- Coordinate evaluation of `0 : EmpiricalSpace n`. -/
@[simp] theorem EmpiricalSpace.zero_apply {n : ℕ} (i : Fin n) :
    (0 : EmpiricalSpace n) i = 0 := rfl

/-- Coordinate evaluation of addition on `EmpiricalSpace n`. -/
@[simp] theorem EmpiricalSpace.add_apply {n : ℕ} (u v : EmpiricalSpace n) (i : Fin n) :
    (u + v) i = u i + v i := rfl

/-- Coordinate evaluation of subtraction on `EmpiricalSpace n`. -/
@[simp] theorem EmpiricalSpace.sub_apply {n : ℕ} (u v : EmpiricalSpace n) (i : Fin n) :
    (u - v) i = u i - v i := rfl

/-- Coordinate evaluation of negation on `EmpiricalSpace n`. -/
@[simp] theorem EmpiricalSpace.neg_apply {n : ℕ} (u : EmpiricalSpace n) (i : Fin n) :
    (-u) i = -u i := rfl

/-- Coordinate evaluation of scalar multiplication on `EmpiricalSpace n`. -/
@[simp] theorem EmpiricalSpace.smul_apply {n : ℕ} (c : ℝ) (u : EmpiricalSpace n) (i : Fin n) :
    (c • u) i = c * u i := rfl

/-- Coordinate evaluation of a finite sum in `EmpiricalSpace n`. -/
@[simp] theorem EmpiricalSpace.sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EmpiricalSpace n) (i : Fin n) :
    (∑ l ∈ s, f l) i = ∑ l ∈ s, f l i :=
  Finset.sum_apply i s f

/-- Canonical embedding of `EmpiricalSpace n` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def empiricalToEuclidean (n : ℕ) (u : EmpiricalSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 u

/-- Coordinate evaluation of `empiricalToEuclidean`. -/
@[simp, grind =] theorem empiricalToEuclidean_apply {n : ℕ} (u : EmpiricalSpace n) (i : Fin n) :
    empiricalToEuclidean n u i = u i := rfl

/-- Euclidean $\ell_2$ metric space structure on `EmpiricalSpace n` induced via
`empiricalToEuclidean n : EmpiricalSpace n → EuclideanSpace ℝ (Fin n)`. -/
noncomputable instance instMetricSpaceEmpiricalSpace (n : ℕ) :
    MetricSpace (EmpiricalSpace n) :=
  MetricSpace.induced (empiricalToEuclidean n) (WithLp.toLp_injective 2) inferInstance

/-- `empiricalToEuclidean n` is an isometry from `EmpiricalSpace n` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem isometry_empiricalToEuclidean (n : ℕ) : Isometry (empiricalToEuclidean n) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Squared Euclidean distance on `EmpiricalSpace n` equals the sum of squared coordinate
differences. -/
theorem EmpiricalSpace.dist_sq {n : ℕ} (u v : EmpiricalSpace n) :
    (dist u v) ^ 2 = ∑ i : Fin n, (u i - v i) ^ 2 := by
  change (dist (empiricalToEuclidean n u) (empiricalToEuclidean n v)) ^ 2 =
    ∑ i : Fin n, (u i - v i) ^ 2
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]
  rfl

/-- Column-wise $\ell_2$ normalization condition on a design matrix
$x : \mathrm{Fin}\ n \to \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$: each column $j$
has squared Euclidean norm at most $n$. -/
@[expose] def columnNormBound {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, ∑ i : Fin n, (x i j) ^ 2 ≤ (n : ℝ)

/-- Definitional expansion of `columnNormBound`. -/
@[simp, grind =] theorem columnNormBound_def {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    columnNormBound x ↔ ∀ j : Fin d, ∑ i : Fin n, (x i j) ^ 2 ≤ (n : ℝ) := Iff.rfl

/-- Characterization of `columnNormBound` via the square-root column $\ell_2$-norm. -/
theorem columnNormBound_iff_sqrt {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    columnNormBound x ↔
      ∀ j : Fin d, Real.sqrt (∑ i : Fin n, (x i j) ^ 2) ≤ Real.sqrt n := by
  refine forall_congr' fun j ↦ ?_
  exact (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg n)).symm

/-- Normalized $\ell_1$-convex hull image
$\mathrm{absconv}_1(X / \sqrt{n}; R) = \{X \theta / \sqrt{n} : \|\theta\|_1 \le R\}$ in
`EmpiricalSpace n`. -/
@[expose] noncomputable def l1BallImage {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (R : ℝ) : Set (EmpiricalSpace n) :=
  {v | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
    v = fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)}

/-- Definitional expansion of `l1BallImage`. -/
@[simp, grind =] theorem l1BallImage_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (R : ℝ) :
    l1BallImage x R =
      {v | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
        v = fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)} := rfl

/-! ### 3. Maurey's Empirical Method and Covering of the $\ell_1$-Convex Hull -/

private lemma max_add_max_neg (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht, add_zero]
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), abs_of_nonpos ht, zero_add]

private lemma max_sub_max_neg (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]

private lemma sum_pi_fin_succ {A : Type*} [Fintype A] {m : ℕ} (F : (Fin (m + 1) → A) → ℝ) :
    (∑ ω : Fin (m + 1) → A, F ω) =
      ∑ a : A, ∑ ω : Fin m → A, F (Fin.cons a ω : Fin (m + 1) → A) := by
  rw [← Fintype.sum_prod_type fun p : A × (Fin m → A) ↦ F (Fin.cons p.1 p.2)]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ A)
    (fun p : A × (Fin m → A) ↦ F (Fin.cons p.1 p.2)) F (fun _ ↦ rfl)).symm

private lemma prod_fin_cons {A : Type*} {m : ℕ} (p : A → ℝ) (a : A) (ω : Fin m → A) :
    (∏ l : Fin (m + 1), p ((Fin.cons a ω : Fin (m + 1) → A) l)) =
      p a * ∏ l : Fin m, p (ω l) := by
  rw [Fin.prod_univ_succ]
  rfl

private lemma sum_fin_cons {A : Type*} {m : ℕ} (y : A → ℝ) (a : A) (ω : Fin m → A) :
    (∑ l : Fin (m + 1), y ((Fin.cons a ω : Fin (m + 1) → A) l)) =
      y a + ∑ l : Fin m, y (ω l) := by
  rw [Fin.sum_univ_succ]
  rfl

private lemma maurey_scalar_moments {A : Type*} [Fintype A] {p y : A → ℝ}
    (hp_sum : ∑ a : A, p a = 1) (hy_mean : ∑ a : A, p a * y a = 0) (m : ℕ) :
    (∑ ω : Fin m → A, ∏ l : Fin m, p (ω l)) = 1 ∧
      (∑ ω : Fin m → A, (∏ l : Fin m, p (ω l)) * (∑ l : Fin m, y (ω l))) = 0 ∧
      (∑ ω : Fin m → A, (∏ l : Fin m, p (ω l)) * (∑ l : Fin m, y (ω l)) ^ 2) =
        (m : ℝ) * (∑ a : A, p a * (y a) ^ 2) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rcases ih with ⟨hW, hM1, hM2⟩
    let W : (Fin m → A) → ℝ := fun ω ↦ ∏ l : Fin m, p (ω l)
    let S : (Fin m → A) → ℝ := fun ω ↦ ∑ l : Fin m, y (ω l)
    have hW' : ∑ ω : Fin m → A, W ω = 1 := hW
    have hM1' : ∑ ω : Fin m → A, W ω * S ω = 0 := hM1
    have hM2' : ∑ ω : Fin m → A, W ω * (S ω) ^ 2 =
        (m : ℝ) * (∑ a : A, p a * (y a) ^ 2) := hM2
    have hW_succ : (∑ ω : Fin (m + 1) → A, ∏ l : Fin (m + 1), p (ω l)) = 1 := by
      rw [sum_pi_fin_succ]
      simp_rw [prod_fin_cons, ← Finset.mul_sum, hW, mul_one, hp_sum]
    have hM1_succ :
        (∑ ω : Fin (m + 1) → A,
          (∏ l : Fin (m + 1), p (ω l)) * (∑ l : Fin (m + 1), y (ω l))) = 0 := by
      rw [sum_pi_fin_succ]
      have hinner : ∀ a : A,
          (∑ ω : Fin m → A,
            (∏ l : Fin (m + 1), p ((Fin.cons a ω : Fin (m + 1) → A) l)) *
              (∑ l : Fin (m + 1), y ((Fin.cons a ω : Fin (m + 1) → A) l))) =
            (p a * y a) * (∑ ω : Fin m → A, W ω) +
              p a * (∑ ω : Fin m → A, W ω * S ω) := fun a ↦ by
        simp_rw [prod_fin_cons, sum_fin_cons]
        change (∑ ω : Fin m → A, (p a * W ω) * (y a + S ω)) = _
        simp_rw [show ∀ ω, (p a * W ω) * (y a + S ω) =
          (p a * y a) * W ω + p a * (W ω * S ω) from fun _ ↦ by ring]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hinner, hW', hM1', mul_one, mul_zero, add_zero]
      exact hy_mean
    have hM2_succ :
        (∑ ω : Fin (m + 1) → A,
          (∏ l : Fin (m + 1), p (ω l)) * (∑ l : Fin (m + 1), y (ω l)) ^ 2) =
          ((m + 1 : ℕ) : ℝ) * (∑ a : A, p a * (y a) ^ 2) := by
      rw [sum_pi_fin_succ]
      have hinner : ∀ a : A,
          (∑ ω : Fin m → A,
            (∏ l : Fin (m + 1), p ((Fin.cons a ω : Fin (m + 1) → A) l)) *
              (∑ l : Fin (m + 1), y ((Fin.cons a ω : Fin (m + 1) → A) l)) ^ 2) =
            (p a * (y a) ^ 2) * (∑ ω : Fin m → A, W ω) +
              (2 * (p a * y a)) * (∑ ω : Fin m → A, W ω * S ω) +
              p a * (∑ ω : Fin m → A, W ω * (S ω) ^ 2) := fun a ↦ by
        simp_rw [prod_fin_cons, sum_fin_cons]
        change (∑ ω : Fin m → A, (p a * W ω) * (y a + S ω) ^ 2) = _
        simp_rw [show ∀ ω, (p a * W ω) * (y a + S ω) ^ 2 =
          (p a * (y a) ^ 2) * W ω + (2 * (p a * y a)) * (W ω * S ω) +
            p a * (W ω * (S ω) ^ 2) from fun _ ↦ by ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hinner, hW', hM1', hM2', mul_one, mul_zero, add_zero]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    exact ⟨hW_succ, hM1_succ, hM2_succ⟩

private lemma exists_le_of_weighted_sum_le {α : Type*} [Fintype α] {W D : α → ℝ} {B : ℝ}
    (hW_nonneg : ∀ a, 0 ≤ W a) (hW_sum : ∑ a : α, W a = 1)
    (hsum : ∑ a : α, W a * D a ≤ B) :
    ∃ a : α, D a ≤ B := by
  by_contra! hgt
  have hpos : ∃ a ∈ Finset.univ, 0 < W a := by
    by_contra! hle0
    have h0 : ∑ a : α, W a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ le_antisymm (hle0 a ha) (hW_nonneg a)
    linarith
  rcases hpos with ⟨a₀, ha₀, hWa₀⟩
  have hlt : B < ∑ a : α, W a * D a := by
    calc B = ∑ a : α, W a * B := by rw [← Finset.sum_mul, hW_sum, one_mul]
      _ < ∑ a : α, W a * D a :=
        Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hgt a).le (hW_nonneg a))
          ⟨a₀, ha₀, mul_lt_mul_of_pos_left (hgt a₀) hWa₀⟩
  linarith

/-- Maurey's empirical covering number bound for the normalized $\ell_1$-convex hull: under
`columnNormBound x` with $n > 0$,
$R \ge 0$, and $\varepsilon > 0$,
$N(\varepsilon, \mathrm{absconv}_1(X/\sqrt{n}; R), \|\cdot\|_2) \le
(2d + 1)^{\lceil R^2/\varepsilon^2 \rceil}$. -/
theorem l1BallImage_coveringNumber_le {n d : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    coveringNumber ε (l1BallImage x R) ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by
  classical
  let k : ℕ := ⌈R ^ 2 / ε ^ 2⌉₊
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hR0 : R = 0 := by
      have hdiv_le : R ^ 2 / ε ^ 2 ≤ 0 := Nat.ceil_eq_zero.mp hk0
      have hsq_nonpos : R ^ 2 ≤ 0 := by
        by_contra! hpos
        exact not_lt_of_ge hdiv_le (div_pos hpos (sq_pos_of_pos hε))
      exact sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg R))
    have hnet0 : IsENet ({0} : Finset (EmpiricalSpace n)) ε (l1BallImage x R) := by
      rw [isENet_iff]
      rintro v ⟨θ, hθ, hv_eq⟩
      rw [hR0] at hθ
      have hθ0 : θ = 0 := l1norm_eq_zero_iff.mp (le_antisymm hθ (l1norm_nonneg θ))
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      have hv0 : v = 0 := by
        ext i
        rw [hv_eq]
        simp [hθ0]
      rw [hv0, dist_self]
      exact hε.le
    calc coveringNumber ε (l1BallImage x R)
      _ ≤ (({0} : Finset (EmpiricalSpace n)).card : WithTop ℕ) := coveringNumber_le_card hnet0
      _ = (2 * d + 1) ^ k := by simp [hk0]
  · have hR_pos : 0 < R := by
      by_contra! hR_le
      have hR0 : R = 0 := le_antisymm hR_le hR
      simp [k, hR0] at hk_pos
    let A : Type := Option (Fin d ⊕ Fin d)
    have hcard_A : Fintype.card A = 2 * d + 1 := by
      simp only [A, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    let c : Fin d → EmpiricalSpace n := fun j i ↦ (1 / Real.sqrt n) * x i j
    have hc_norm : ∀ j : Fin d, ∑ i : Fin n, (c j i) ^ 2 ≤ 1 := fun j ↦ by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsum : (∑ i : Fin n, (c j i) ^ 2) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (x i j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [c]
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]
      rw [hsum]
      exact (inv_mul_le_iff₀ hn_pos).mpr (by simpa using hcol j)
    let g : A → EmpiricalSpace n := fun a ↦
      match a with
      | none => 0
      | some (Sum.inl j) => R • c j
      | some (Sum.inr j) => (-R) • c j
    have hg_norm : ∀ a : A, ∑ i : Fin n, (g a i) ^ 2 ≤ R ^ 2 := fun a ↦ by
      cases a with
      | none =>
        simpa [g] using sq_nonneg R
      | some s =>
        cases s with
        | inl j =>
          have h1 : (∑ i : Fin n, (g (some (Sum.inl j)) i) ^ 2) =
              R ^ 2 * ∑ i : Fin n, (c j i) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [g, EmpiricalSpace.smul_apply]
            ring
          rw [h1]
          exact mul_le_of_le_one_right (sq_nonneg R) (hc_norm j)
        | inr j =>
          have h1 : (∑ i : Fin n, (g (some (Sum.inr j)) i) ^ 2) =
              R ^ 2 * ∑ i : Fin n, (c j i) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [g, EmpiricalSpace.smul_apply]
            ring
          rw [h1]
          exact mul_le_of_le_one_right (sq_nonneg R) (hc_norm j)
    let avg : (Fin k → A) → EmpiricalSpace n :=
      fun ω ↦ (k : ℝ)⁻¹ • ∑ l : Fin k, g (ω l)
    let T : Finset (EmpiricalSpace n) := Finset.univ.image avg
    have hT_card : (T.card : WithTop ℕ) ≤ (2 * d + 1) ^ k := by
      have hle : T.card ≤ (2 * d + 1) ^ k := by
        calc T.card ≤ (Finset.univ : Finset (Fin k → A)).card := Finset.card_image_le
          _ = Fintype.card (Fin k → A) := Finset.card_univ
          _ = (2 * d + 1) ^ k := by simp [hcard_A]
      exact (WithTop.coe_le_coe.mpr hle).trans_eq (by push_cast; rfl)
    have hT_net : IsENet T ε (l1BallImage x R) := by
      rw [isENet_iff]
      rintro v ⟨θ, hθ, hv_eq⟩
      have hv_coord : ∀ i : Fin n, v i = ∑ j : Fin d, θ j * c j i := fun i ↦ by
        have hvi : v i = (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) :=
          congrFun hv_eq i
        rw [hvi]
        dsimp [c]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      let p : A → ℝ := fun a ↦
        match a with
        | none => 1 - l1norm θ / R
        | some (Sum.inl j) => max (θ j) 0 / R
        | some (Sum.inr j) => max (-θ j) 0 / R
      have hp_nonneg : ∀ a : A, 0 ≤ p a := fun a ↦ by
        cases a with
        | none =>
          dsimp [p]
          rw [sub_nonneg, div_le_one hR_pos]
          exact hθ
        | some s =>
          cases s with
          | inl j => exact div_nonneg (le_max_right _ _) hR
          | inr j => exact div_nonneg (le_max_right _ _) hR
      have hp_sum : ∑ a : A, p a = 1 := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        change (1 - l1norm θ / R) +
          ((∑ j : Fin d, max (θ j) 0 / R) + ∑ j : Fin d, max (-θ j) 0 / R) = 1
        rw [← Finset.sum_add_distrib]
        have hsum_j : (∑ j : Fin d, (max (θ j) 0 / R + max (-θ j) 0 / R)) =
            l1norm θ / R := by
          rw [l1norm_def, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← add_div, max_add_max_neg]
        rw [hsum_j]
        ring
      have hpg_mean : ∀ i : Fin n, (∑ a : A, p a * g a i) = v i := fun i ↦ by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        simp only [p, g, EmpiricalSpace.zero_apply, EmpiricalSpace.smul_apply,
          mul_zero, zero_add, ← Finset.sum_add_distrib]
        rw [hv_coord i]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hR_ne : R ≠ 0 := hR_pos.ne'
        have hdiff : (max (θ j) 0 / R) * (R * c j i) +
            (max (-θ j) 0 / R) * (-R * c j i) =
            (max (θ j) 0 - max (-θ j) 0) * c j i := by
          field_simp [hR_ne]
          ring
        rw [hdiff, max_sub_max_neg]
      let W : (Fin k → A) → ℝ := fun ω ↦ ∏ l : Fin k, p (ω l)
      have hW_nonneg : ∀ ω : Fin k → A, 0 ≤ W ω := fun ω ↦
        Finset.prod_nonneg fun l _ ↦ hp_nonneg (ω l)
      have hW_sum : ∑ ω : Fin k → A, W ω = 1 :=
        (maurey_scalar_moments hp_sum (y := fun _ ↦ 0) (by simp) k).1
      have hcoord_var : ∀ i : Fin n,
          (∑ ω : Fin k → A, W ω * (∑ l : Fin k, (g (ω l) i - v i)) ^ 2) ≤
            (k : ℝ) * (∑ a : A, p a * (g a i) ^ 2) := fun i ↦ by
        let y : A → ℝ := fun a ↦ g a i - v i
        have hy_mean : ∑ a : A, p a * y a = 0 := by
          dsimp [y]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpg_mean i, hp_sum,
            one_mul, sub_self]
        rw [(maurey_scalar_moments hp_sum hy_mean k).2.2]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
        have hexp : (∑ a : A, p a * (y a) ^ 2) =
            (∑ a : A, p a * (g a i) ^ 2) - (v i) ^ 2 := by
          dsimp [y]
          simp_rw [show ∀ a, p a * (g a i - v i) ^ 2 =
            p a * (g a i) ^ 2 - 2 * v i * (p a * g a i) + p a * (v i) ^ 2
            from fun _ ↦ by ring]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hpg_mean i, hp_sum]
          ring
        linarith [sq_nonneg (v i)]
      have htotal_var :
          (∑ ω : Fin k → A, W ω * ∑ i : Fin n, (∑ l : Fin k, (g (ω l) i - v i)) ^ 2) ≤
            (k : ℝ) * R ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc (∑ i : Fin n, ∑ ω : Fin k → A, W ω * (∑ l : Fin k, (g (ω l) i - v i)) ^ 2)
          _ ≤ ∑ i : Fin n, (k : ℝ) * (∑ a : A, p a * (g a i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_var i
          _ = (k : ℝ) * ∑ a : A, p a * (∑ i : Fin n, (g a i) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum]
          _ ≤ (k : ℝ) * ∑ a : A, p a * R ^ 2 := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hg_norm a) (hp_nonneg a))
              (Nat.cast_nonneg k)
          _ = (k : ℝ) * R ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
      have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
      have hk_ne : (k : ℝ) ≠ 0 := hk_real_pos.ne'
      have hdist_id : ∀ ω : Fin k → A,
          dist v (avg ω) ^ 2 =
            ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (∑ l : Fin k, (g (ω l) i - v i)) ^ 2 := fun ω ↦ by
        rw [EmpiricalSpace.dist_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [avg, EmpiricalSpace.smul_apply, EmpiricalSpace.sum_apply]
        have hsum_sub : (∑ l : Fin k, (g (ω l) i - v i)) =
            (∑ l : Fin k, g (ω l) i) - (k : ℝ) * v i := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [hsum_sub]
        field_simp [hk_ne]
        ring
      have hexp_dist :
          (∑ ω : Fin k → A, W ω * dist v (avg ω) ^ 2) ≤ ε ^ 2 := by
        simp_rw [hdist_id,
          show ∀ ω : Fin k → A,
            W ω * (((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (∑ l : Fin k, (g (ω l) i - v i)) ^ 2) =
            ((k : ℝ) ^ 2)⁻¹ * (W ω * ∑ i : Fin n, (∑ l : Fin k, (g (ω l) i - v i)) ^ 2)
            from fun _ ↦ by ring,
          ← Finset.mul_sum]
        have h1 : ((k : ℝ) ^ 2)⁻¹ *
            (∑ ω : Fin k → A, W ω * ∑ i : Fin n, (∑ l : Fin k, (g (ω l) i - v i)) ^ 2) ≤
            ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * R ^ 2) :=
          mul_le_mul_of_nonneg_left htotal_var (by positivity)
        have h2 : ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * R ^ 2) = R ^ 2 / k := by
          field_simp [hk_ne]
        have h3 : R ^ 2 / (k : ℝ) ≤ ε ^ 2 := by
          have hceil : R ^ 2 / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil (R ^ 2 / ε ^ 2)
          rw [div_le_iff₀ hk_real_pos, ← div_le_iff₀' (sq_pos_of_pos hε)]
          exact hceil
        exact (h1.trans_eq h2).trans h3
      obtain ⟨ω₀, hω₀⟩ := exists_le_of_weighted_sum_le hW_nonneg hW_sum hexp_dist
      refine ⟨avg ω₀, Finset.mem_image_of_mem avg (Finset.mem_univ ω₀), ?_⟩
      nlinarith [dist_nonneg (x := v) (y := avg ω₀), hε.le]
    exact (coveringNumber_le_card hT_net).trans hT_card

/-- Covering number bound for the $\ell_1$-ball $\mathcal{B}_1^d(R)$ in
`EuclideanSpace ℝ (Fin d)` (`\label{tab:list}` `coveringNumber_l1Ball_le`): for $R \ge 0$ and
$\varepsilon > 0$,
$N(\varepsilon, \mathcal{B}_1^d(R), \|\cdot\|_2) \le
(2d + 1)^{\lceil R^2/\varepsilon^2 \rceil}$. -/
theorem coveringNumber_l1Ball_le {d : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    coveringNumber ε (l1Ball d R) ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hnet0 : IsENet ({0} : Finset (EuclideanSpace ℝ (Fin 0))) ε (l1Ball 0 R) := by
      rw [isENet_iff]
      intro θ _
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      have hθ0 : θ = 0 := Subsingleton.elim θ 0
      rw [hθ0, dist_self]
      exact hε.le
    calc coveringNumber ε (l1Ball 0 R)
      _ ≤ (({0} : Finset (EuclideanSpace ℝ (Fin 0))).card : WithTop ℕ) :=
        coveringNumber_le_card hnet0
      _ = (2 * 0 + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by simp
  · let x : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ WithLp.toLp 2 (fun j : Fin d ↦ if i = j then Real.sqrt d else 0)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hcol : columnNormBound x := fun j ↦ by
      have hsum : (∑ i : Fin d, (x i j) ^ 2) = (d : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp [x, Real.sq_sqrt hd_pos.le]
        · intro i _ hij
          simp [x, hij]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      exact hsum.le
    have hsub : l1Ball d R ⊆ empiricalToEuclidean d '' l1BallImage x R := by
      intro θ hθ
      let v : EmpiricalSpace d := fun i ↦ θ i
      refine ⟨v, ⟨θ, hθ, ?_⟩, rfl⟩
      ext i
      change θ i = (1 / Real.sqrt d) * @inner ℝ _ _ θ (x i)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_eq_single i]
      · simp only [x, ↓reduceIte]
        have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        field_simp [hsqrt_ne]
      · intro j _ hji
        have hij : i ≠ j := hji.symm
        simp [x, hij]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    calc coveringNumber ε (l1Ball d R)
      _ ≤ coveringNumber ε (empiricalToEuclidean d '' l1BallImage x R) :=
        coveringNumber_subset ε hsub
      _ ≤ coveringNumber ε (l1BallImage x R) :=
        coveringNumber_image_le_of_dist_le (f := empiricalToEuclidean d)
          (fun _ _ ↦ le_rfl) ε (l1BallImage x R)
      _ ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ :=
        l1BallImage_coveringNumber_le hR hε x hcol hd

end Papers.arxiv_2602_02285
