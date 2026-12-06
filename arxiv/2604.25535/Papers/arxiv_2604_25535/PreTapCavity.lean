module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.InterpolatedCavity

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Cavity Spin-Covariance Decay (Lemma 6) and Row-Scaling Derivatives

Proof of **Lemma 6** (cavity spin-covariance decay $\mathbb{E}[m_{(A), ij}^2]
\le C / K_n$) together with the reusable tilt, continuity, integrability, row-scaling derivative,
and canonical law reduction lemmas used for Lemma 7 in `PreTapBounds.lean`.

## Main declarations

- `Papers.arxiv_2604_25535.delta_condMag_sq_le`: inductive cavity bound
  $\mathbb{E}_g[(\delta_i m_j^{[A \cup \{i\}]}(\tau))^2] \le C_{\mathrm{var}} / K_n$.
- `lemma_var_cavity`, `lemma_var`, `lemma_var_sk`: **Lemma 6**, proving $\mathbb{E}[m_{(A),
  ij}^2] \le C / K_n$ uniformly in $n > 0$,
  $u \in [0, 1]$, $A \subseteq [n]$, and distinct $i, j \notin A$, together with its pure-$W$
  specialization at $u = 1$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.1 (`arxiv.tex`, lines 688--694): Lemma 6.
  - Appendix C (`arxiv.tex`, lines 2160--2254): proof of Lemma 6.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### General tilt bridges, spin-covariance bounds, and `scaleRowOutside` helpers -/

private lemma isingExpect_eq_gibbsTiltExpect {V : Type*} [Fintype V] [DecidableEq V]
    (J₀ : Matrix V V ℝ) (b₀ : V → ℝ) (H₀ ε : (V → Bool) → ℝ) (x : ℝ)
    (hH : ∀ σ : V → Bool, H₀ σ + x * ε σ = -isingHamiltonian J₀ b₀ σ)
    (f : (V → Bool) → ℝ) :
    isingExpect 1 J₀ b₀ f = gibbsTiltExpect H₀ ε x f := by
  rw [isingExpect_eq_fintype_sum, gibbsTiltExpect_def, gibbsTiltPartition_def]
  have hbw : ∀ σ : V → Bool,
      isingBoltzmannWeight 1 J₀ b₀ σ = Real.exp (H₀ σ + x * ε σ) := by
    intro σ
    rw [isingBoltzmannWeight_def, neg_one_mul, ← hH σ]
  simp_rw [hbw]

private lemma gibbsTiltExpect_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x c : ℝ) (f : (V → Bool) → ℝ) :
    gibbsTiltExpect H₀ ε x (fun σ ↦ c * f σ) = c * gibbsTiltExpect H₀ ε x f := by
  rw [gibbsTiltExpect_def, gibbsTiltExpect_def, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

private lemma gibbsTiltExpect_sum {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} (S : Finset ι) (H₀ ε : (V → Bool) → ℝ) (x : ℝ)
    (f : ι → (V → Bool) → ℝ) :
    gibbsTiltExpect H₀ ε x (fun σ ↦ ∑ k ∈ S, f k σ) =
      ∑ k ∈ S, gibbsTiltExpect H₀ ε x (f k) := by
  simp_rw [gibbsTiltExpect_def]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem isingSpinCov_singleton_eq {V : Type*} [Fintype V]
    (J₀ : Matrix V V ℝ) (b₀ : V → ℝ) (k j : V) :
    isingSpinCov 1 J₀ b₀ {k} {j} =
      isingExpect 1 J₀ b₀ (fun σ ↦ isingSpin (σ k) * isingSpin (σ j)) -
        isingExpect 1 J₀ b₀ (fun σ ↦ isingSpin (σ k)) *
          isingExpect 1 J₀ b₀ (fun σ ↦ isingSpin (σ j)) := by
  have hk : isingSpinProd ({k} : Finset V) = fun σ ↦ isingSpin (σ k) :=
    funext (isingSpinProd_singleton k)
  have hj : isingSpinProd ({j} : Finset V) = fun σ ↦ isingSpin (σ j) :=
    funext (isingSpinProd_singleton j)
  rw [isingSpinCov_def, hk, hj]

theorem abs_condSpinCovGen_le_two {n : ℕ} {A : Finset (Fin n)}
    (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) {i j : Fin n}
    (hi : i ∉ A) (hj : j ∉ A) (τ : Fin n → Bool) :
    |condSpinCovGen A J b i j τ| ≤ 2 := by
  rw [condSpinCovGen_of_notMem J b hi hj τ, isingSpinCov_singleton_eq]
  let μ := isingGibbsMeasure 1 (submatrixCompl A J) (condField A J b τ)
  have h1 : |isingExpect 1 (submatrixCompl A J) (condField A J b τ)
      (fun σ ↦ isingSpin (σ ⟨i, hi⟩) * isingSpin (σ ⟨j, hj⟩))| ≤ 1 := by
    rw [isingExpect_def]
    calc |∫ σ, isingSpin (σ ⟨i, hi⟩) * isingSpin (σ ⟨j, hj⟩) ∂μ|
        ≤ ∫ σ, |isingSpin (σ ⟨i, hi⟩) * isingSpin (σ ⟨j, hj⟩)| ∂μ := abs_integral_le_integral_abs
      _ = 1 := by simp [μ, abs_mul, abs_isingSpin]
  have h2 : |isingExpect 1 (submatrixCompl A J) (condField A J b τ)
      (fun σ ↦ isingSpin (σ ⟨i, hi⟩))| ≤ 1 := by
    simpa [condMagGen_of_notMem J b hi τ] using abs_condMagGen_le_one A J b i τ
  have h3 : |isingExpect 1 (submatrixCompl A J) (condField A J b τ)
      (fun σ ↦ isingSpin (σ ⟨j, hj⟩))| ≤ 1 := by
    simpa [condMagGen_of_notMem J b hj τ] using abs_condMagGen_le_one A J b j τ
  have hmul : |isingExpect 1 (submatrixCompl A J) (condField A J b τ)
        (fun σ ↦ isingSpin (σ ⟨i, hi⟩)) *
      isingExpect 1 (submatrixCompl A J) (condField A J b τ)
        (fun σ ↦ isingSpin (σ ⟨j, hj⟩))| ≤ 1 := by
    rw [abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact (abs_sub _ _).trans (by linarith)

theorem condSpinCovGen_self {n : ℕ} {B : Finset (Fin n)}
    (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) {j : Fin n} (hj : j ∉ B)
    (τ : Fin n → Bool) :
    condSpinCovGen B J b j j τ = 1 - condMagGen B J b j τ ^ 2 := by
  rw [condSpinCovGen_of_notMem J b hj hj τ, condMagGen_of_notMem J b hj τ,
    isingSpinCov_singleton_eq]
  have hsq : (fun σ : ComplIdx B → Bool ↦ isingSpin (σ ⟨j, hj⟩) * isingSpin (σ ⟨j, hj⟩)) =
      fun _ ↦ (1 : ℝ) := by
    ext σ; simpa [sq] using isingSpin_sq (σ ⟨j, hj⟩)
  have hone : isingExpect 1 (submatrixCompl B J) (condField B J b τ) (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [isingExpect_def, integral_const, probReal_univ, one_smul]
  rw [hsq, hone, sq]

theorem abs_condSpinCovGen_self_le_one {n : ℕ} {B : Finset (Fin n)}
    (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) {j : Fin n} (hj : j ∉ B)
    (τ : Fin n → Bool) :
    |condSpinCovGen B J b j j τ| ≤ 1 := by
  rw [condSpinCovGen_self J b hj τ]
  have hm := abs_condMagGen_le_one B J b j τ
  have hsq : condMagGen B J b j τ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm]
  rw [abs_of_nonneg (by linarith)]
  nlinarith [sq_nonneg (condMagGen B J b j τ)]

theorem condSpinCovGen_sq_le_deltaOp_sq {n : ℕ} {A : Finset (Fin n)}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm) (b : Fin n → ℝ)
    {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) (τ : Fin n → Bool) :
    condSpinCovGen A J b i j τ ^ 2 ≤ deltaOp i (condMagGen (insert i A) J b j) τ ^ 2 := by
  rw [condSpinCovGen_eq_one_sub_sq_mul_deltaOp hJ b hi hj hij τ, mul_pow]
  have hm := abs_condMagGen_le_one A J b i τ
  have h1 : 0 ≤ 1 - condMagGen A J b i τ ^ 2 := by nlinarith [abs_le.mp hm]
  have h2 : 1 - condMagGen A J b i τ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (condMagGen A J b i τ)]
  calc (1 - condMagGen A J b i τ ^ 2) ^ 2 * deltaOp i (condMagGen (insert i A) J b j) τ ^ 2
      ≤ 1 * deltaOp i (condMagGen (insert i A) J b j) τ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ h1 h2) (sq_nonneg _)
    _ = _ := one_mul _

theorem scaleRowOutside_one {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    scaleRowOutside B i 1 M = M := by
  ext a c
  simp [scaleRowOutside_apply]

theorem scaleRowOutside_apply_of_ne {n : ℕ} (B : Finset (Fin n)) {i a c : Fin n}
    (ha : a ≠ i) (hc : c ≠ i) (θ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    scaleRowOutside B i θ M a c = M a c := by
  have h : ¬ ((a = i ∧ c ∉ B) ∨ (c = i ∧ a ∉ B)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact ha h
    · exact hc h
  rw [scaleRowOutside_apply, ite_eq_right_iff.mpr fun hc' ↦ False.elim (h hc')]

theorem scaleRowOutside_apply_of_mem_of_notMem {n : ℕ} {B : Finset (Fin n)} {i r : Fin n}
    (_hi : i ∈ B) (hr : r ∉ B) (θ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    scaleRowOutside B i θ M r i = θ * M r i ∧ scaleRowOutside B i θ M i r = θ * M i r := by
  have h1 : (r = i ∧ i ∉ B) ∨ (i = i ∧ r ∉ B) := Or.inr ⟨rfl, hr⟩
  have h2 : (i = i ∧ r ∉ B) ∨ (r = i ∧ i ∉ B) := Or.inl ⟨rfl, hr⟩
  exact ⟨by rw [scaleRowOutside_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)],
    by rw [scaleRowOutside_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]⟩

theorem scaleRowOutside_submatrixCompl {n : ℕ} {A : Finset (Fin n)} {i : Fin n}
    (θ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    submatrixCompl (insert i A) (scaleRowOutside (insert i A) i θ M) =
      submatrixCompl (insert i A) M := by
  ext r c
  rw [submatrixCompl_apply, submatrixCompl_apply]
  have hri : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
  have hci : c.1 ≠ i := fun h ↦ c.2 (Finset.mem_insert.mpr (Or.inl h))
  exact scaleRowOutside_apply_of_ne (insert i A) hri hci θ M

/-! ### Continuity and integration helpers -/

theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem integrable_sq_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ} (_hM : 0 ≤ M)
    (hbdd : ∀ x, |f x| ≤ M) :
    Integrable (fun x ↦ f x ^ 2) μ := by
  refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (M ^ 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2

theorem continuous_isingExpect_param {X V : Type*} [TopologicalSpace X]
    [Fintype V] {J : X → Matrix V V ℝ} {b : X → V → ℝ}
    (hJ : ∀ r s : V, Continuous fun x ↦ J x r s)
    (hb : ∀ r : V, Continuous fun x ↦ b x r)
    (f : (V → Bool) → ℝ) :
    Continuous fun x ↦ isingExpect 1 (J x) (b x) f := by
  classical
  have hbw : ∀ σ : V → Bool, Continuous fun x ↦ isingBoltzmannWeight 1 (J x) (b x) σ := by
    intro σ
    simp only [isingBoltzmannWeight_def, isingHamiltonian_def]
    refine Real.continuous_exp.comp (continuous_const.mul (Continuous.sub ?_ ?_))
    · refine continuous_const.mul (continuous_sum_finset _ fun r _ ↦
        continuous_sum_finset _ fun s _ ↦ ?_)
      exact ((hJ r s).mul continuous_const).mul continuous_const
    · exact continuous_sum_finset _ fun r _ ↦ (hb r).mul continuous_const
  simp_rw [isingExpect_eq_fintype_sum]
  refine Continuous.div ?_ ?_ ?_
  · exact continuous_sum_finset _ fun σ _ ↦ (hbw σ).mul continuous_const
  · exact continuous_sum_finset _ fun σ _ ↦ hbw σ
  · intro x
    exact (Finset.sum_pos (fun σ _ ↦ isingBoltzmannWeight_pos 1 (J x) (b x) σ)
      Finset.univ_nonempty).ne'

theorem continuous_condMagGen_param {X : Type*} [TopologicalSpace X]
    {n : ℕ} (B : Finset (Fin n)) {J : X → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hJ : ∀ r s : Fin n, Continuous fun x ↦ J x r s)
    {j : Fin n} (hj : j ∉ B) (τ : Fin n → Bool) :
    Continuous fun x ↦ condMagGen B (J x) b j τ := by
  simp_rw [condMagGen_of_notMem _ b hj τ]
  have hJ' : ∀ r s : ComplIdx B, Continuous fun x ↦ submatrixCompl B (J x) r s :=
    fun r s ↦ by simp only [submatrixCompl_apply]; exact hJ r.1 s.1
  have hb' : ∀ r : ComplIdx B, Continuous fun x ↦ condField B (J x) b τ r := by
    intro r
    simp only [condField_apply]
    exact continuous_const.add (continuous_sum_finset _ fun a _ ↦ (hJ r.1 a).mul continuous_const)
  exact continuous_isingExpect_param hJ' hb' _

theorem continuous_condSpinCovGen_param {X : Type*} [TopologicalSpace X]
    {n : ℕ} (B : Finset (Fin n)) {J : X → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hJ : ∀ r s : Fin n, Continuous fun x ↦ J x r s)
    {k j : Fin n} (hk : k ∉ B) (hj : j ∉ B) (τ : Fin n → Bool) :
    Continuous fun x ↦ condSpinCovGen B (J x) b k j τ := by
  simp_rw [condSpinCovGen_of_notMem _ b hk hj τ, isingSpinCov_singleton_eq]
  have hJ' : ∀ r s : ComplIdx B, Continuous fun x ↦ submatrixCompl B (J x) r s :=
    fun r s ↦ by simp only [submatrixCompl_apply]; exact hJ r.1 s.1
  have hb' : ∀ r : ComplIdx B, Continuous fun x ↦ condField B (J x) b τ r := by
    intro r
    simp only [condField_apply]
    exact continuous_const.add (continuous_sum_finset _ fun a _ ↦ (hJ r.1 a).mul continuous_const)
  exact (continuous_isingExpect_param hJ' hb' _).sub
    ((continuous_isingExpect_param hJ' hb' _).mul (continuous_isingExpect_param hJ' hb' _))

theorem continuous_canonicalSKMatrix_entry {n : ℕ} (t : ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    Continuous fun g : UpperTriIdx n → ℝ ↦ canonicalSKMatrix t V g a c := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · simp only [canonicalSKMatrix_apply_of_lt t V _ hlt]
    exact continuous_const.mul (continuous_apply _)
  · simp [continuous_const]
  · simp only [canonicalSKMatrix_apply_of_gt t V _ hgt]
    exact continuous_const.mul (continuous_apply _)

theorem continuous_scaleRowOutside_pair {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (V : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦
      scaleRowOutside B i p.1 (canonicalSKMatrix 1 V p.2) a c := by
  have hcan : Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦
      canonicalSKMatrix 1 V p.2 a c :=
    (continuous_canonicalSKMatrix_entry 1 V a c).comp continuous_snd
  by_cases hc : (a = i ∧ c ∉ B) ∨ (c = i ∧ a ∉ B)
  · have hfn : (fun p : ℝ × (UpperTriIdx n → ℝ) ↦
        scaleRowOutside B i p.1 (canonicalSKMatrix 1 V p.2) a c) =
        fun p ↦ p.1 * canonicalSKMatrix 1 V p.2 a c := by
      ext p
      rw [scaleRowOutside_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)]
    rw [hfn]
    exact continuous_fst.mul hcan
  · have hfn : (fun p : ℝ × (UpperTriIdx n → ℝ) ↦
        scaleRowOutside B i p.1 (canonicalSKMatrix 1 V p.2) a c) =
        fun p ↦ canonicalSKMatrix 1 V p.2 a c := by
      ext p
      rw [scaleRowOutside_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]
    rw [hfn]
    exact hcan

theorem continuous_scaleRowOutside_slice {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (s : ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    Continuous fun g : UpperTriIdx n → ℝ ↦
      scaleRowOutside B i s (canonicalSKMatrix 1 V g) a c :=
  (continuous_scaleRowOutside_pair B i V a c).comp (continuous_const.prodMk continuous_id)

/-! ### Derivatives of row-scaled and coordinate-perturbed cavity observables -/

private lemma scale_tilt_hamiltonian_eq {n : ℕ} {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (τ : Fin n → Bool)
    (s₀ : Bool) (x : ℝ) (σ' : ComplIdx (insert i A) → Bool) :
    (-isingHamiltonian (submatrixCompl (insert i A) (scaleRowOutside (insert i A) i 0 J))
        (condField (insert i A) (scaleRowOutside (insert i A) i 0 J) b
          (Function.update τ i s₀)) σ') +
      x * (∑ k : ComplIdx (insert i A), J k.1 i * (isingSpin s₀ * isingSpin (σ' k))) =
    -isingHamiltonian (submatrixCompl (insert i A) (scaleRowOutside (insert i A) i x J))
      (condField (insert i A) (scaleRowOutside (insert i A) i x J) b
        (Function.update τ i s₀)) σ' := by
  let B := insert i A
  have hiB : i ∈ B := Finset.mem_insert_self i A
  have hcf : ∀ r : ComplIdx (insert i A),
      condField (insert i A) (scaleRowOutside (insert i A) i x J) b
          (Function.update τ i s₀) r =
        condField (insert i A) (scaleRowOutside (insert i A) i 0 J) b
          (Function.update τ i s₀) r +
          x * (J r.1 i * isingSpin s₀) := by
    intro r
    have hri : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
    simp only [condField_apply, Finset.sum_insert hi, Function.update_self]
    have hA : ∑ a ∈ A, scaleRowOutside (insert i A) i x J r.1 a *
          isingSpin (Function.update τ i s₀ a) =
        ∑ a ∈ A, scaleRowOutside (insert i A) i 0 J r.1 a *
          isingSpin (Function.update τ i s₀ a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
      rw [scaleRowOutside_apply_of_ne _ hri hai, scaleRowOutside_apply_of_ne _ hri hai]
    have hxi := (scaleRowOutside_apply_of_mem_of_notMem hiB r.2 x J).1
    have h0i := (scaleRowOutside_apply_of_mem_of_notMem hiB r.2 0 J).1
    rw [hA, hxi, h0i]
    ring
  rw [scaleRowOutside_submatrixCompl x J, scaleRowOutside_submatrixCompl 0 J,
    isingHamiltonian_def, isingHamiltonian_def]
  simp_rw [hcf, add_mul]
  rw [Finset.sum_add_distrib]
  have hlin : x * ∑ k : ComplIdx (insert i A), J k.1 i * (isingSpin s₀ * isingSpin (σ' k)) =
      ∑ k : ComplIdx (insert i A), x * (J k.1 i * isingSpin s₀) * isingSpin (σ' k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlin]
  ring

theorem hasDerivAt_condMagGen_scale {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hjB : j ∉ insert i A) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (τ : Fin n → Bool) (s₀ : Bool) (s : ℝ) :
    HasDerivAt
      (fun x ↦ condMagGen (insert i A) (scaleRowOutside (insert i A) i x J) b j
        (Function.update τ i s₀))
      (isingSpin s₀ * ∑ k : ComplIdx (insert i A),
        J k.1 i * condSpinCovGen (insert i A) (scaleRowOutside (insert i A) i s J) b k.1 j
          (Function.update τ i s₀)) s := by
  let B := insert i A
  let τ' := Function.update τ i s₀
  let J₀ := scaleRowOutside B i 0 J
  let H₀ : (ComplIdx B → Bool) → ℝ :=
    fun σ' ↦ -isingHamiltonian (submatrixCompl B J₀) (condField B J₀ b τ') σ'
  let ε : (ComplIdx B → Bool) → ℝ :=
    fun σ' ↦ ∑ k : ComplIdx B, J k.1 i * (isingSpin s₀ * isingSpin (σ' k))
  have hH : ∀ (x : ℝ) (σ' : ComplIdx B → Bool),
      H₀ σ' + x * ε σ' =
        -isingHamiltonian (submatrixCompl B (scaleRowOutside B i x J))
          (condField B (scaleRowOutside B i x J) b τ') σ' :=
    fun x σ' ↦ scale_tilt_hamiltonian_eq hi J b τ s₀ x σ'
  have hfn : (fun x ↦ condMagGen B (scaleRowOutside B i x J) b j τ') =
      fun x ↦ gibbsTiltExpect H₀ ε x (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩)) := by
    ext x
    rw [condMagGen_of_notMem _ b hjB τ']
    exact isingExpect_eq_gibbsTiltExpect _ _ H₀ ε x (hH x) _
  rw [hfn]
  have hterm1 : gibbsTiltExpect H₀ ε s (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩) * ε σ') =
      ∑ k : ComplIdx B, (J k.1 i * isingSpin s₀) *
        gibbsTiltExpect H₀ ε s (fun σ' ↦ isingSpin (σ' k) * isingSpin (σ' ⟨j, hjB⟩)) := by
    have heq : (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩) * ε σ') =
        fun σ' ↦ ∑ k : ComplIdx B,
          (J k.1 i * isingSpin s₀) * (isingSpin (σ' k) * isingSpin (σ' ⟨j, hjB⟩)) := by
      ext σ'; dsimp only [ε]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, gibbsTiltExpect_sum]
    exact Finset.sum_congr rfl fun k _ ↦ gibbsTiltExpect_const_mul H₀ ε s _ _
  have hterm2 : gibbsTiltExpect H₀ ε s ε =
      ∑ k : ComplIdx B, (J k.1 i * isingSpin s₀) *
        gibbsTiltExpect H₀ ε s (fun σ' ↦ isingSpin (σ' k)) := by
    have heq : ε = fun σ' ↦ ∑ k : ComplIdx B,
        (J k.1 i * isingSpin s₀) * isingSpin (σ' k) := by
      ext σ'; dsimp only [ε]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc gibbsTiltExpect H₀ ε s ε
        = gibbsTiltExpect H₀ ε s (fun σ' ↦ ∑ k : ComplIdx B,
            (J k.1 i * isingSpin s₀) * isingSpin (σ' k)) :=
          congrArg (gibbsTiltExpect H₀ ε s) heq
      _ = ∑ k : ComplIdx B, gibbsTiltExpect H₀ ε s
            (fun σ' ↦ (J k.1 i * isingSpin s₀) * isingSpin (σ' k)) :=
          gibbsTiltExpect_sum _ H₀ ε s _
      _ = _ := Finset.sum_congr rfl fun k _ ↦ gibbsTiltExpect_const_mul H₀ ε s _ _
  refine (hasDerivAt_gibbsTiltExpect H₀ ε (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩)) s).congr_deriv ?_
  rw [hterm1, hterm2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condSpinCovGen_of_notMem _ b k.2 hjB τ', isingSpinCov_singleton_eq,
    isingExpect_eq_gibbsTiltExpect _ _ H₀ ε s (hH s),
    isingExpect_eq_gibbsTiltExpect _ _ H₀ ε s (hH s),
    isingExpect_eq_gibbsTiltExpect _ _ H₀ ε s (hH s)]
  ring

private lemma hasDerivAt_delta_condMagGen_scale {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hjB : j ∉ insert i A) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (τ : Fin n → Bool) (s : ℝ) :
    HasDerivAt
      (fun x ↦ deltaOp i (condMagGen (insert i A) (scaleRowOutside (insert i A) i x J) b j) τ)
      (∑ k : ComplIdx (insert i A),
        J k.1 i * epsOp i
          (condSpinCovGen (insert i A) (scaleRowOutside (insert i A) i s J) b k.1 j) τ) s := by
  have hd := ((hasDerivAt_condMagGen_scale hi hjB J b τ true s).fun_sub
    (hasDerivAt_condMagGen_scale hi hjB J b τ false s)).const_mul (1 / 2 : ℝ)
  have hfn : (fun x ↦ (1 / 2 : ℝ) *
      (condMagGen (insert i A) (scaleRowOutside (insert i A) i x J) b j
          (Function.update τ i true) -
        condMagGen (insert i A) (scaleRowOutside (insert i A) i x J) b j
          (Function.update τ i false))) =
      fun x ↦ deltaOp i (condMagGen (insert i A) (scaleRowOutside (insert i A) i x J) b j) τ := by
    ext x; rw [deltaOp_def]
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  simp only [isingSpin_true, isingSpin_false, one_mul, neg_one_mul, sub_neg_eq_add, epsOp_def]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma coord_tilt_hamiltonian_eq {n : ℕ} {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsVarianceProfile V)
    (b : Fin n → ℝ) (τ : Fin n → Bool) (s₀ : Bool) (s : ℝ)
    (k : ComplIdx (insert i A)) (g : UpperTriIdx n → ℝ) (y : ℝ)
    (σ' : ComplIdx (insert i A) → Bool)
    (hki : k.1 ≠ i := fun h ↦ k.2 (Finset.mem_insert.mpr (Or.inl h))) :
    let B := insert i A
    let r_k := upperIdxPair hki
    let J (z : ℝ) := scaleRowOutside B i s (canonicalSKMatrix 1 V (Function.update g r_k z))
    let τ' := Function.update τ i s₀
    (-isingHamiltonian (submatrixCompl B (J 0)) (condField B (J 0) b τ') σ') +
      (s * Real.sqrt (V k.1 i) * y) * (isingSpin s₀ * isingSpin (σ' k)) =
    -isingHamiltonian (submatrixCompl B (J y)) (condField B (J y) b τ') σ' := by
  intro B r_k J τ'
  let c := s * Real.sqrt (V k.1 i)
  have hiB : i ∈ B := Finset.mem_insert_self i A
  have hsub : submatrixCompl B (J y) = submatrixCompl B (J 0) := by
    dsimp only [J]
    rw [scaleRowOutside_submatrixCompl s _, scaleRowOutside_submatrixCompl s _]
    ext r d
    simp only [submatrixCompl_apply]
    rcases eq_or_ne r.1 d.1 with heq | hne
    · simp [heq]
    · have hri : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
      have hdi : d.1 ≠ i := fun h ↦ d.2 (Finset.mem_insert.mpr (Or.inl h))
      have hne_pair : upperIdxPair hne ≠ r_k := by
        intro hp
        rcases (upperIdxPair_eq_iff hne hki).mp hp with ⟨_, h⟩ | ⟨h, _⟩
        · exact hdi h
        · exact hri h
      simp [canonicalSKMatrix_apply_ne 1 hV.isSymm _ hne, Function.update_of_ne hne_pair]
  have hcf : ∀ r : ComplIdx B,
      condField B (J y) b τ' r =
        condField B (J 0) b τ' r + (if r = k then c * y * isingSpin s₀ else 0) := by
    intro r
    have hri : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
    simp only [condField_apply, B, Finset.sum_insert hi, τ', Function.update_self]
    have hA : ∑ a ∈ A, J y r.1 a * isingSpin (Function.update τ i s₀ a) =
        ∑ a ∈ A, J 0 r.1 a * isingSpin (Function.update τ i s₀ a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
      dsimp only [J]
      rw [scaleRowOutside_apply_of_ne B hri hai, scaleRowOutside_apply_of_ne B hri hai]
      rcases eq_or_ne r.1 a with heq | hne
      · simp [heq]
      · have hne_pair : upperIdxPair hne ≠ r_k := by
          intro hp
          rcases (upperIdxPair_eq_iff hne hki).mp hp with ⟨_, h⟩ | ⟨h, _⟩
          · exact hai h
          · exact hri h
        simp [canonicalSKMatrix_apply_ne 1 hV.isSymm _ hne, Function.update_of_ne hne_pair]
    rw [hA]
    by_cases hrk : r = k
    · rw [hrk]
      have hJy : J y k.1 i = c * y := by
        dsimp only [J]
        rw [(scaleRowOutside_apply_of_mem_of_notMem hiB k.2 s _).1,
          canonicalSKMatrix_apply_ne 1 hV.isSymm _ hki, one_mul, Function.update_self]
        dsimp only [c, r_k]; ring
      have hJ0 : J 0 k.1 i = 0 := by
        dsimp only [J]
        rw [(scaleRowOutside_apply_of_mem_of_notMem hiB k.2 s _).1,
          canonicalSKMatrix_apply_ne 1 hV.isSymm _ hki, one_mul, Function.update_self]
        ring
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hJy, hJ0]
      ring
    · have hne_rk : r.1 ≠ k.1 := fun h ↦ hrk (Subtype.ext h)
      have hne_pair : upperIdxPair hri ≠ r_k := by
        intro hp
        rcases (upperIdxPair_eq_iff hri hki).mp hp with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne_rk h
        · exact hri h
      have hJy : J y r.1 i = J 0 r.1 i := by
        dsimp only [J]
        rw [(scaleRowOutside_apply_of_mem_of_notMem hiB r.2 s _).1,
          (scaleRowOutside_apply_of_mem_of_notMem hiB r.2 s _).1,
          canonicalSKMatrix_apply_ne 1 hV.isSymm _ hri,
          canonicalSKMatrix_apply_ne 1 hV.isSymm _ hri,
          Function.update_of_ne hne_pair, Function.update_of_ne hne_pair]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrk h)), hJy, add_zero]
  rw [hsub, isingHamiltonian_def, isingHamiltonian_def]
  simp_rw [hcf, add_mul]
  rw [Finset.sum_add_distrib]
  have hite : ∑ r : ComplIdx B, (if r = k then c * y * isingSpin s₀ else 0) * isingSpin (σ' r) =
      c * y * (isingSpin s₀ * isingSpin (σ' k)) := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hite]
  change _ + c * y * (isingSpin s₀ * isingSpin (σ' k)) = _
  ring

theorem hasDerivAt_coord_condMagGen_and_cov_update {n : ℕ} {A : Finset (Fin n)}
    {i j : Fin n} (hi : i ∉ A) (hjB : j ∉ insert i A) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsVarianceProfile V) (b : Fin n → ℝ) (τ : Fin n → Bool) (s₀ : Bool) (s : ℝ)
    (k : ComplIdx (insert i A)) (g : UpperTriIdx n → ℝ) (x : ℝ)
    (hki : k.1 ≠ i := fun h ↦ k.2 (Finset.mem_insert.mpr (Or.inl h))) :
    let B := insert i A
    let r_k := upperIdxPair hki
    let J (y : ℝ) := scaleRowOutside B i s (canonicalSKMatrix 1 V (Function.update g r_k y))
    let c := s * Real.sqrt (V k.1 i)
    HasDerivAt (fun y ↦ condMagGen B (J y) b j (Function.update τ i s₀))
      (c * isingSpin s₀ * condSpinCovGen B (J x) b k.1 j (Function.update τ i s₀)) x ∧
    HasDerivAt (fun y ↦ condSpinCovGen B (J y) b k.1 j (Function.update τ i s₀))
      (-2 * c * isingSpin s₀ *
        (condMagGen B (J x) b k.1 (Function.update τ i s₀) *
          condSpinCovGen B (J x) b k.1 j (Function.update τ i s₀))) x := by
  intro B r_k J c
  let τ' := Function.update τ i s₀
  let J₀ := J 0
  let H₀ : (ComplIdx B → Bool) → ℝ :=
    fun σ' ↦ -isingHamiltonian (submatrixCompl B J₀) (condField B J₀ b τ') σ'
  let ε_k : (ComplIdx B → Bool) → ℝ := fun σ' ↦ isingSpin s₀ * isingSpin (σ' k)
  have hε_sq : ∀ σ', ε_k σ' ^ 2 = 1 := fun σ' ↦ by
    simp only [ε_k]; rw [mul_pow, isingSpin_sq, isingSpin_sq, one_mul]
  have hH : ∀ (y : ℝ) (σ' : ComplIdx B → Bool),
      H₀ σ' + (c * y) * ε_k σ' =
        -isingHamiltonian (submatrixCompl B (J y)) (condField B (J y) b τ') σ' :=
    fun y σ' ↦ coord_tilt_hamiltonian_eq hi hV b τ s₀ s k g y σ' hki
  have hcov_eq : ∀ y : ℝ,
      gibbsTiltExpect H₀ ε_k (c * y) (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩) * ε_k σ') -
        gibbsTiltExpect H₀ ε_k (c * y) (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩)) *
          gibbsTiltExpect H₀ ε_k (c * y) ε_k =
        isingSpin s₀ * condSpinCovGen B (J y) b k.1 j τ' := by
    intro y
    have he1 : (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩) * ε_k σ') =
        fun σ' ↦ isingSpin s₀ * (isingSpin (σ' k) * isingSpin (σ' ⟨j, hjB⟩)) := by
      ext σ'; dsimp only [ε_k]; ring
    have he2 : ε_k = fun σ' ↦ isingSpin s₀ * isingSpin (σ' k) := rfl
    rw [he1, gibbsTiltExpect_const_mul]
    conv_lhs => rhs; rhs; rw [he2, gibbsTiltExpect_const_mul]
    rw [condSpinCovGen_of_notMem _ b k.2 hjB τ', isingSpinCov_singleton_eq,
      isingExpect_eq_gibbsTiltExpect _ _ H₀ ε_k (c * y) (hH y),
      isingExpect_eq_gibbsTiltExpect _ _ H₀ ε_k (c * y) (hH y),
      isingExpect_eq_gibbsTiltExpect _ _ H₀ ε_k (c * y) (hH y)]
    ring
  have hmag_eq : ∀ y : ℝ,
      gibbsTiltExpect H₀ ε_k (c * y) ε_k = isingSpin s₀ * condMagGen B (J y) b k.1 τ' := by
    intro y
    have he2 : ε_k = fun σ' ↦ isingSpin s₀ * isingSpin (σ' k) := rfl
    rw [he2, gibbsTiltExpect_const_mul, condMagGen_of_notMem _ b k.2 τ',
      isingExpect_eq_gibbsTiltExpect _ _ H₀ ε_k (c * y) (hH y)]
  have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have hsq_spin : isingSpin s₀ * isingSpin s₀ = 1 := by simpa [sq] using isingSpin_sq s₀
  constructor
  · have hfn : (fun y ↦ condMagGen B (J y) b j τ') =
        (fun y ↦ gibbsTiltExpect H₀ ε_k y (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩))) ∘
          (fun y ↦ c * y) := by
      ext y
      simp only [Function.comp_apply]
      rw [condMagGen_of_notMem _ b hjB τ']
      exact isingExpect_eq_gibbsTiltExpect _ _ H₀ ε_k (c * y) (hH y) _
    rw [hfn]
    refine ((hasDerivAt_gibbsTiltExpect H₀ ε_k
      (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩)) (c * x)).comp x hlin).congr_deriv ?_
    rw [hcov_eq x]
    ring
  · have hfn : (fun y ↦ condSpinCovGen B (J y) b k.1 j τ') =
        fun y ↦ isingSpin s₀ *
          ((fun z ↦ gibbsTiltExpect H₀ ε_k z (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩) * ε_k σ') -
            gibbsTiltExpect H₀ ε_k z (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩)) *
              gibbsTiltExpect H₀ ε_k z ε_k) ∘ (fun y' ↦ c * y')) y := by
      ext y
      simp only [Function.comp_apply]
      rw [hcov_eq y, ← mul_assoc, hsq_spin, one_mul]
    rw [hfn]
    have hcomp := ((hasDerivAt_gibbsTiltCov_of_sq_eq_one H₀ ε_k hε_sq
      (fun σ' ↦ isingSpin (σ' ⟨j, hjB⟩)) (c * x)).comp x hlin).const_mul (isingSpin s₀)
    refine hcomp.congr_deriv ?_
    rw [hcov_eq x, hmag_eq x]
    calc isingSpin s₀ * (-2 * (isingSpin s₀ * condMagGen B (J x) b k.1 τ') *
            (isingSpin s₀ * condSpinCovGen B (J x) b k.1 j τ') * c)
        = -2 * c * isingSpin s₀ * (isingSpin s₀ * isingSpin s₀) *
            (condMagGen B (J x) b k.1 τ' * condSpinCovGen B (J x) b k.1 j τ') := by ring
      _ = -2 * c * isingSpin s₀ *
            (condMagGen B (J x) b k.1 τ' * condSpinCovGen B (J x) b k.1 j τ') := by
          rw [hsq_spin, mul_one]

private lemma hasDerivAt_coord_condMag_and_cov {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hjB : j ∉ insert i A) {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsVarianceProfile V)
    (b : Fin n → ℝ) (τ : Fin n → Bool) (s : ℝ) (k : ComplIdx (insert i A))
    (g : UpperTriIdx n → ℝ) (x : ℝ)
    (hki : k.1 ≠ i := fun h ↦ k.2 (Finset.mem_insert.mpr (Or.inl h))) :
    let B := insert i A
    let r_k := upperIdxPair hki
    let J (y : ℝ) := scaleRowOutside B i s (canonicalSKMatrix 1 V (Function.update g r_k y))
    HasDerivAt
      (fun y ↦ deltaOp i (condMagGen B (J y) b j) τ * epsOp i (condSpinCovGen B (J y) b k.1 j) τ)
      ((s * Real.sqrt (V k.1 i)) *
        (epsOp i (condSpinCovGen B (J x) b k.1 j) τ ^ 2 -
          2 * deltaOp i (condMagGen B (J x) b j) τ *
            deltaOp i (fun τ' ↦
              condMagGen B (J x) b k.1 τ' * condSpinCovGen B (J x) b k.1 j τ') τ))
      x := by
  intro B r_k J
  let c := s * Real.sqrt (V k.1 i)
  have hs₀ := fun s₀ ↦ hasDerivAt_coord_condMagGen_and_cov_update hi hjB hV b τ s₀ s k g x hki
  have hd_delta : HasDerivAt (fun y ↦ deltaOp i (condMagGen B (J y) b j) τ)
      (c * epsOp i (condSpinCovGen B (J x) b k.1 j) τ) x := by
    have h1 := ((hs₀ true).1.fun_sub (hs₀ false).1).const_mul (1 / 2 : ℝ)
    have hfn : (fun y ↦ (1 / 2 : ℝ) *
        (condMagGen B (J y) b j (Function.update τ i true) -
          condMagGen B (J y) b j (Function.update τ i false))) =
        fun y ↦ deltaOp i (condMagGen B (J y) b j) τ := by ext y; rw [deltaOp_def]
    rw [hfn] at h1
    refine h1.congr_deriv ?_
    simp only [isingSpin_true, isingSpin_false, epsOp_def]; ring
  have hd_eps : HasDerivAt (fun y ↦ epsOp i (condSpinCovGen B (J y) b k.1 j) τ)
      (-2 * c * deltaOp i
        (fun τ' ↦ condMagGen B (J x) b k.1 τ' * condSpinCovGen B (J x) b k.1 j τ') τ) x := by
    have h1 := ((hs₀ true).2.fun_add (hs₀ false).2).const_mul (1 / 2 : ℝ)
    have hfn : (fun y ↦ (1 / 2 : ℝ) *
        (condSpinCovGen B (J y) b k.1 j (Function.update τ i true) +
          condSpinCovGen B (J y) b k.1 j (Function.update τ i false))) =
        fun y ↦ epsOp i (condSpinCovGen B (J y) b k.1 j) τ := by ext y; rw [epsOp_def]
    rw [hfn] at h1
    refine h1.congr_deriv ?_
    simp only [isingSpin_true, isingSpin_false, deltaOp_def]; ring
  refine (hd_delta.mul hd_eps).congr_deriv ?_
  simp only [c]; ring

/-! ### Section 1: Proof of Lemma 6 -/

private lemma alg_var_step_bound {y₁ y₂ d₁ d₂ δ : ℝ} (hy₁ : |y₁| ≤ 1) (hy₂ : |y₂| ≤ 1) :
    ((1 / 2 : ℝ) * ((1 - y₁ ^ 2) * d₁ + (1 - y₂ ^ 2) * d₂)) ^ 2 -
      2 * δ * ((1 / 2 : ℝ) * (y₁ * ((1 - y₁ ^ 2) * d₁) - y₂ * ((1 - y₂ ^ 2) * d₂))) ≤
      (d₁ ^ 2 + d₂ ^ 2) / 2 + δ ^ 2 := by
  let x₁ := (1 - y₁ ^ 2) * d₁
  let x₂ := (1 - y₂ ^ 2) * d₂
  have h1 : -2 * δ * ((1 / 2 : ℝ) * (y₁ * x₁ - y₂ * x₂)) ≤
      ((1 / 2 : ℝ) * (y₁ * x₁ - y₂ * x₂)) ^ 2 + δ ^ 2 := by
    nlinarith [sq_nonneg (((1 / 2 : ℝ) * (y₁ * x₁ - y₂ * x₂)) + δ)]
  have h2 : ((1 / 2 : ℝ) * (x₁ + x₂)) ^ 2 + ((1 / 2 : ℝ) * (y₁ * x₁ - y₂ * x₂)) ^ 2 ≤
      ((1 + y₁ ^ 2) * x₁ ^ 2 + (1 + y₂ ^ 2) * x₂ ^ 2) / 2 := by
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ * x₁ + y₂ * x₂)]
  have hpoly : ∀ y : ℝ, |y| ≤ 1 → (1 + y ^ 2) * (1 - y ^ 2) ^ 2 ≤ 1 := by
    intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    have hnn : 0 ≤ y ^ 2 * (1 - y ^ 2) := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)
    nlinarith [sq_nonneg (y ^ 2)]
  have hx₁ : (1 + y₁ ^ 2) * x₁ ^ 2 ≤ d₁ ^ 2 := by
    dsimp [x₁]
    calc (1 + y₁ ^ 2) * ((1 - y₁ ^ 2) * d₁) ^ 2
        = ((1 + y₁ ^ 2) * (1 - y₁ ^ 2) ^ 2) * d₁ ^ 2 := by ring
      _ ≤ 1 * d₁ ^ 2 := mul_le_mul_of_nonneg_right (hpoly y₁ hy₁) (sq_nonneg d₁)
      _ = d₁ ^ 2 := one_mul _
  have hx₂ : (1 + y₂ ^ 2) * x₂ ^ 2 ≤ d₂ ^ 2 := by
    dsimp [x₂]
    calc (1 + y₂ ^ 2) * ((1 - y₂ ^ 2) * d₂) ^ 2
        = ((1 + y₂ ^ 2) * (1 - y₂ ^ 2) ^ 2) * d₂ ^ 2 := by ring
      _ ≤ 1 * d₂ ^ 2 := mul_le_mul_of_nonneg_right (hpoly y₂ hy₂) (sq_nonneg d₂)
      _ = d₂ ^ 2 := one_mul _
  linarith

theorem sum_compl_le_mul_cRow {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsVarianceProfile V)
    (hV_le : ∀ a c : Fin n, V a c ≤ t * S n a c) (B : Finset (Fin n)) (i : Fin n)
    (s : Finset (ComplIdx B)) :
    ∑ k ∈ s, V i k.1 ≤ t * cRow S := by
  let emb : ComplIdx B ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  calc ∑ k ∈ s, V i k.1
      = ∑ x ∈ s.map emb, V i x := (Finset.sum_map s emb _).symm
    _ ≤ ∑ x : Fin n, V i x := Finset.sum_le_univ_sum_of_nonneg fun x ↦ hV.nonneg i x
    _ ≤ ∑ x : Fin n, t * S n i x := Finset.sum_le_sum fun x _ ↦ hV_le i x
    _ = t * ∑ x : Fin n, S n i x := (Finset.mul_sum _ _ _).symm
    _ ≤ t * rowSumNorm (S n) :=
        mul_le_mul_of_nonneg_left
          (sum_row_le_rowSumNorm_of_nonneg (hK.isVarianceProfile hn).nonneg i) ht
    _ ≤ t * cRow S := mul_le_mul_of_nonneg_left (hK.rowSumNorm_le_cRow hn) ht

private lemma delta_condMag_step_bound {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsVarianceProfile V) {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hjB : j ∉ insert i A) (b : Fin n → ℝ) (τ : Fin n → Bool)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hrow : ∑ k ∈ Finset.univ.filter (fun k : ComplIdx (insert i A) ↦ k.1 ≠ j), V i k.1 ≤ R)
    (hstep : ∀ (k : ComplIdx (insert i A)), k.1 ≠ j → ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ s₀ : Bool,
      ∫ g, (deltaOp k.1 (condMagGen (insert k.1 (insert i A))
        (scaleRowOutside (insert i A) i s (canonicalSKMatrix 1 V g)) b j)
        (Function.update τ i s₀)) ^ 2 ∂stdUpperGaussianMeasure n ≤ M) :
    ∫ g, (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b j) τ) ^ 2
      ∂stdUpperGaussianMeasure n ≤
      Real.exp R * (3 * V i j) + (Real.exp R - 1) * M := by
  let B := insert i A
  have hiB : i ∈ B := Finset.mem_insert_self i A
  let J_s (x : ℝ) (g : UpperTriIdx n → ℝ) := scaleRowOutside B i x (canonicalSKMatrix 1 V g)
  let φ : ℝ → ℝ := fun s ↦
    ∫ g, (deltaOp i (condMagGen B (J_s s g) b j) τ) ^ 2 ∂stdUpperGaussianMeasure n
  let I_k (k : ComplIdx B) (s : ℝ) (g : UpperTriIdx n → ℝ) : ℝ :=
    epsOp i (condSpinCovGen B (J_s s g) b k.1 j) τ ^ 2 -
      2 * deltaOp i (condMagGen B (J_s s g) b j) τ *
        deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b k.1 τ' *
          condSpinCovGen B (J_s s g) b k.1 j τ') τ
  let φ' : ℝ → ℝ := fun s ↦
    ∑ k : ComplIdx B, 2 * s * V i k.1 * ∫ g, I_k k s g ∂stdUpperGaussianMeasure n
  have hφ0 : φ 0 = 0 := by
    have hzero : ∀ g, deltaOp i (condMagGen B (J_s 0 g) b j) τ = 0 := by
      intro g
      rw [deltaOp_def, condMagGen_of_notMem _ b hjB, condMagGen_of_notMem _ b hjB]
      have hcf : condField B (J_s 0 g) b (Function.update τ i true) =
          condField B (J_s 0 g) b (Function.update τ i false) := by
        ext r
        simp only [condField_apply, B, Finset.sum_insert hi, Function.update_self]
        have h0i := (scaleRowOutside_apply_of_mem_of_notMem hiB r.2 0 (canonicalSKMatrix 1 V g)).1
        have hA : ∑ a ∈ A, J_s 0 g r.1 a * isingSpin (Function.update τ i true a) =
            ∑ a ∈ A, J_s 0 g r.1 a * isingSpin (Function.update τ i false a) :=
          Finset.sum_congr rfl fun a ha ↦ by
            have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
            rw [Function.update_of_ne hai, Function.update_of_ne hai]
        dsimp only [J_s] at h0i hA ⊢
        simp only [h0i, zero_mul, hA]
      rw [hcf, sub_self, mul_zero]
    simp only [φ, hzero, zero_pow two_ne_zero, integral_zero]
  have hcm_pair : ∀ (τ₁ : Fin n → Bool),
      Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦ condMagGen B (J_s p.1 p.2) b j τ₁ :=
    fun τ₁ ↦ continuous_condMagGen_param B (continuous_scaleRowOutside_pair B i V) hjB τ₁
  have hδ_cont : Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦
      deltaOp i (condMagGen B (J_s p.1 p.2) b j) τ := by
    simp only [deltaOp_def]
    exact continuous_const.mul ((hcm_pair _).sub (hcm_pair _))
  have hF_cont : Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦
      (deltaOp i (condMagGen B (J_s p.1 p.2) b j) τ) ^ 2 := hδ_cont.pow 2
  have hF_slice_cont : ∀ x : ℝ, Continuous fun g : UpperTriIdx n → ℝ ↦
      (deltaOp i (condMagGen B (J_s x g) b j) τ) ^ 2 :=
    fun x ↦ hF_cont.comp (continuous_const.prodMk continuous_id)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (fun s _ ↦ (hF_slice_cont s).aestronglyMeasurable)
      (fun s _ ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun g ↦
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    change |(deltaOp i (condMagGen B (J_s s g) b j) τ) ^ 2| ≤ 1
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_deltaOp_le i (abs_condMagGen_le_one B _ b j) τ)
  have hcov_slice : ∀ (k : ComplIdx B) (s : ℝ) (τ₁ : Fin n → Bool),
      Continuous fun g ↦ condSpinCovGen B (J_s s g) b k.1 j τ₁ :=
    fun k s τ₁ ↦ continuous_condSpinCovGen_param B (continuous_scaleRowOutside_slice B i s V)
      k.2 hjB τ₁
  have hmag_slice : ∀ (k : ComplIdx B) (s : ℝ) (τ₁ : Fin n → Bool),
      Continuous fun g ↦ condMagGen B (J_s s g) b k.1 τ₁ :=
    fun k s τ₁ ↦ continuous_condMagGen_param B (continuous_scaleRowOutside_slice B i s V) k.2 τ₁
  have hIk_cont : ∀ (k : ComplIdx B) (s : ℝ), Continuous (I_k k s) := by
    intro k s
    have heps : Continuous fun g ↦ epsOp i (condSpinCovGen B (J_s s g) b k.1 j) τ := by
      simp only [epsOp_def]
      exact continuous_const.mul ((hcov_slice k s _).add (hcov_slice k s _))
    have hdmc : Continuous fun g ↦ deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b k.1 τ' *
        condSpinCovGen B (J_s s g) b k.1 j τ') τ := by
      simp only [deltaOp_def]
      exact continuous_const.mul (((hmag_slice k s _).mul (hcov_slice k s _)).sub
        ((hmag_slice k s _).mul (hcov_slice k s _)))
    exact (heps.pow 2).sub ((continuous_const.mul
      (hδ_cont.comp (continuous_const.prodMk continuous_id))).mul hdmc)
  have hIk_bdd : ∀ (k : ComplIdx B) (s : ℝ) (g : UpperTriIdx n → ℝ), |I_k k s g| ≤ 8 := by
    intro k s g
    simp only [I_k]
    have h1 := abs_epsOp_le i (abs_condSpinCovGen_le_two (J_s s g) b k.2 hjB) τ
    have h2 := abs_deltaOp_le i (abs_condMagGen_le_one B (J_s s g) b j) τ
    have h3 : |deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b k.1 τ' *
        condSpinCovGen B (J_s s g) b k.1 j τ') τ| ≤ 2 := by
      refine abs_deltaOp_le i (fun τ' ↦ ?_) τ
      rw [abs_mul]
      calc _ ≤ 1 * 2 := mul_le_mul (abs_condMagGen_le_one B _ b k.1 τ')
            (abs_condSpinCovGen_le_two _ b k.2 hjB τ') (abs_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    have hsq1 : epsOp i (condSpinCovGen B (J_s s g) b k.1 j) τ ^ 2 ≤ 4 := by
      calc _ = |epsOp i _ τ| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 := by norm_num
    have hpr : |2 * deltaOp i (condMagGen B (J_s s g) b j) τ *
        deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b k.1 τ' *
          condSpinCovGen B (J_s s g) b k.1 j τ') τ| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      nlinarith [abs_nonneg (deltaOp i (condMagGen B (J_s s g) b j) τ),
        abs_nonneg (deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b k.1 τ' *
          condSpinCovGen B (J_s s g) b k.1 j τ') τ)]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
  have hIk_int : ∀ (k : ComplIdx B) (s : ℝ),
      Integrable (I_k k s) (stdUpperGaussianMeasure n) :=
    fun k s ↦ Integrable.of_bound (hIk_cont k s).aestronglyMeasurable 8
      (Filter.Eventually.of_forall fun g ↦ by simpa [Real.norm_eq_abs] using hIk_bdd k s g)
  have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
    intro s _
    let hki (k : ComplIdx B) : k.1 ≠ i := fun h ↦ k.2 (Finset.mem_insert.mpr (Or.inl h))
    let r_k (k : ComplIdx B) : UpperTriIdx n := upperIdxPair (hki k)
    let term (k : ComplIdx B) (x : ℝ) (g : UpperTriIdx n → ℝ) : ℝ :=
      2 * deltaOp i (condMagGen B (J_s x g) b j) τ *
        (canonicalSKMatrix 1 V g k.1 i * epsOp i (condSpinCovGen B (J_s x g) b k.1 j) τ)
    let F_d (x : ℝ) (g : UpperTriIdx n → ℝ) : ℝ := ∑ k : ComplIdx B, term k x g
    have hterm_cont : ∀ (k : ComplIdx B) (x : ℝ), Continuous (term k x) := by
      intro k x
      have hcan := continuous_canonicalSKMatrix_entry 1 V k.1 i
      have heps : Continuous fun g ↦ epsOp i (condSpinCovGen B (J_s x g) b k.1 j) τ := by
        simp only [epsOp_def]
        exact continuous_const.mul ((hcov_slice k x _).add (hcov_slice k x _))
      exact (continuous_const.mul (hδ_cont.comp (continuous_const.prodMk continuous_id))).mul
        (hcan.mul heps)
    have hFd_cont : Continuous (F_d s) := continuous_sum_finset _ fun k _ ↦ hterm_cont k s
    let bound_k (k : ComplIdx B) (g : UpperTriIdx n → ℝ) : ℝ :=
      4 * Real.sqrt (V k.1 i) * |g (r_k k)|
    let bound (g : UpperTriIdx n → ℝ) : ℝ := ∑ k : ComplIdx B, bound_k k g
    have hbk_int : ∀ k : ComplIdx B, Integrable (bound_k k) (stdUpperGaussianMeasure n) := by
      intro k; rw [stdUpperGaussianMeasure_def]
      exact (integrable_pi_gaussianReal_abs_coord (r_k k)).const_mul (4 * Real.sqrt (V k.1 i))
    have hbound_int : Integrable bound (stdUpperGaussianMeasure n) :=
      integrable_sum_finset _ fun k _ ↦ hbk_int k
    have hterm_le : ∀ (k : ComplIdx B) (g : UpperTriIdx n → ℝ) (x : ℝ),
        |term k x g| ≤ bound_k k g := by
      intro k g x
      simp only [term, bound_k]
      rw [canonicalSKMatrix_apply_ne 1 hV.isSymm g (hki k), one_mul]
      have h1 := abs_deltaOp_le i (abs_condMagGen_le_one B (J_s x g) b j) τ
      have h2 := abs_epsOp_le i (abs_condSpinCovGen_le_two (J_s x g) b k.2 hjB) τ
      calc |2 * deltaOp i (condMagGen B (J_s x g) b j) τ *
              (Real.sqrt (V k.1 i) * g (r_k k) *
                epsOp i (condSpinCovGen B (J_s x g) b k.1 j) τ)|
          = 2 * Real.sqrt (V k.1 i) * |g (r_k k)| *
              (|deltaOp i (condMagGen B (J_s x g) b j) τ| *
                |epsOp i (condSpinCovGen B (J_s x g) b k.1 j) τ|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_nonneg (Real.sqrt_nonneg _)]; ring
        _ ≤ 2 * Real.sqrt (V k.1 i) * |g (r_k k)| * (1 * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (by positivity)
        _ = 4 * Real.sqrt (V k.1 i) * |g (r_k k)| := by ring
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x g ↦ (deltaOp i (condMagGen B (J_s x g) b j) τ) ^ 2)
      (F' := F_d) (x₀ := s) (s := Set.univ) (bound := bound)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun x ↦ (hF_slice_cont x).aestronglyMeasurable)
      (integrable_sq_of_abs_le (hδ_cont.comp (continuous_const.prodMk continuous_id)).measurable
        zero_le_one fun g ↦ abs_deltaOp_le i (abs_condMagGen_le_one B _ b j) τ)
      hFd_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g x _ ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm_le k g x))
      hbound_int
      (Filter.Eventually.of_forall fun g x _ ↦ by
        have hd1 := hasDerivAt_delta_condMagGen_scale hi hjB (canonicalSKMatrix 1 V g) b τ x
        convert hd1.pow 2 using 1
        simp only [F_d, term, B, J_s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring)).2
    convert hd_int using 1
    have hterm_int : ∀ k : ComplIdx B, Integrable (term k s) (stdUpperGaussianMeasure n) :=
      fun k ↦ (hbk_int k).mono' (hterm_cont k s).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hterm_le k g s)
    change φ' s = ∫ g, (∑ k : ComplIdx B, term k s g) ∂stdUpperGaussianMeasure n
    rw [integral_sum_finset _ fun k _ ↦ hterm_int k]
    simp only [φ']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let G (g : UpperTriIdx n → ℝ) : ℝ :=
      deltaOp i (condMagGen B (J_s s g) b j) τ *
        epsOp i (condSpinCovGen B (J_s s g) b k.1 j) τ
    have hG_cont : Continuous G := by
      refine (hδ_cont.comp (continuous_const.prodMk continuous_id)).mul ?_
      simp only [epsOp_def]
      exact continuous_const.mul ((hcov_slice k s _).add (hcov_slice k s _))
    have hibp := integral_pi_gaussianReal_mul_coord (r_k k) hG_cont.measurable
      ((hIk_cont k s).const_mul (s * Real.sqrt (V k.1 i))).measurable
      (A := 2) (B := |s| * Real.sqrt (V k.1 i) * 8)
      (fun g ↦ by
        dsimp only [G]; rw [abs_mul]
        calc _ ≤ 1 * 2 := mul_le_mul (abs_deltaOp_le i (abs_condMagGen_le_one B _ b j) τ)
              (abs_epsOp_le i (abs_condSpinCovGen_le_two _ b k.2 hjB) τ)
              (abs_nonneg _) zero_le_one
          _ = 2 := one_mul 2)
      (fun g ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hIk_bdd k s g) (by positivity))
      (fun g x ↦ hasDerivAt_coord_condMag_and_cov hi hjB hV b τ s k g x (hki k))
    have hrew : term k s = fun g ↦ (2 * Real.sqrt (V k.1 i)) * (g (r_k k) * G g) := by
      ext g; simp only [term, G, r_k]
      rw [canonicalSKMatrix_apply_ne 1 hV.isSymm g (hki k), one_mul]; ring
    rw [hrew, stdUpperGaussianMeasure_def, integral_const_mul, hibp]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    have hsq : Real.sqrt (V k.1 i) * Real.sqrt (V k.1 i) = V i k.1 := by
      rw [← sq, Real.sq_sqrt (hV.nonneg k.1 i), hV.isSymm.apply k.1 i]
    calc 2 * s * V i k.1 = 2 * s * (Real.sqrt (V k.1 i) * Real.sqrt (V k.1 i)) := by rw [hsq]
      _ = 2 * Real.sqrt (V k.1 i) * (s * Real.sqrt (V k.1 i)) := by ring
  have hineq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ' s ≤ 2 * s * (3 * V i j + R * M + R * φ s) := by
    intro s hs
    let j_sub : ComplIdx B := ⟨j, hjB⟩
    have hsplit : φ' s =
        2 * s * V i j * (∫ g, I_k j_sub s g ∂stdUpperGaussianMeasure n) +
        ∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ j),
          2 * s * V i k.1 * (∫ g, I_k k s g ∂stdUpperGaussianMeasure n) := by
      simp only [φ']; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_sub)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp [Finset.mem_erase, j_sub, Subtype.ext_iff]
    rw [hsplit]
    have hj_term : 2 * s * V i j * (∫ g, I_k j_sub s g ∂stdUpperGaussianMeasure n) ≤
        2 * s * (3 * V i j) := by
      have hint_j : ∫ g, I_k j_sub s g ∂stdUpperGaussianMeasure n ≤ 3 := by
        calc ∫ g, I_k j_sub s g ∂stdUpperGaussianMeasure n
            ≤ ∫ _g, (3 : ℝ) ∂stdUpperGaussianMeasure n := by
              refine integral_mono (hIk_int j_sub s) (integrable_const 3) fun g ↦ ?_
              simp only [I_k, j_sub]
              have h1 := abs_epsOp_le i (abs_condSpinCovGen_self_le_one (J_s s g) b hjB) τ
              have h2 := abs_deltaOp_le i (abs_condMagGen_le_one B (J_s s g) b j) τ
              have h3 : |deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b j τ' *
                  condSpinCovGen B (J_s s g) b j j τ') τ| ≤ 1 := by
                refine abs_deltaOp_le i (fun τ' ↦ ?_) τ
                rw [abs_mul]
                calc _ ≤ 1 * 1 := mul_le_mul (abs_condMagGen_le_one B _ b j τ')
                      (abs_condSpinCovGen_self_le_one _ b hjB τ') (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              have hsq1 : epsOp i (condSpinCovGen B (J_s s g) b j j) τ ^ 2 ≤ 1 := by
                nlinarith [abs_le.mp h1]
              have habs : |deltaOp i (condMagGen B (J_s s g) b j) τ *
                  deltaOp i (fun τ' ↦ condMagGen B (J_s s g) b j τ' *
                    condSpinCovGen B (J_s s g) b j j τ') τ| ≤ 1 := by
                rw [abs_mul]
                calc _ ≤ 1 * 1 := mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              linarith [(abs_le.mp habs).1]
          _ = 3 := by simp
      calc 2 * s * V i j * (∫ g, I_k j_sub s g ∂stdUpperGaussianMeasure n)
          ≤ 2 * s * V i j * 3 :=
            mul_le_mul_of_nonneg_left hint_j (mul_nonneg (by linarith [hs.1]) (hV.nonneg i j))
        _ = 2 * s * (3 * V i j) := by ring
    have hrest_term : (∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ j),
          2 * s * V i k.1 * (∫ g, I_k k s g ∂stdUpperGaussianMeasure n)) ≤
        2 * s * (R * M + R * φ s) := by
      have hk_le : ∀ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ j),
          ∫ g, I_k k s g ∂stdUpperGaussianMeasure n ≤ M + φ s := by
        intro k hk_mem
        have hkj : k.1 ≠ j := (Finset.mem_filter.mp hk_mem).2
        have hj_ins : j ∉ insert k.1 B :=
          Finset.mem_insert.not.mpr (not_or.mpr ⟨hkj.symm, hjB⟩)
        let d (s₀ : Bool) (g : UpperTriIdx n → ℝ) : ℝ :=
          deltaOp k.1 (condMagGen (insert k.1 B) (J_s s g) b j) (Function.update τ i s₀)
        have hd_int : ∀ s₀ : Bool, Integrable (fun g ↦ (d s₀ g) ^ 2)
            (stdUpperGaussianMeasure n) := by
          intro s₀
          have hcm : ∀ τ₁, Continuous fun g ↦ condMagGen (insert k.1 B) (J_s s g) b j τ₁ :=
            fun τ₁ ↦ continuous_condMagGen_param (insert k.1 B)
              (continuous_scaleRowOutside_slice B i s V) hj_ins τ₁
          have hdc : Continuous (d s₀) := by
            simp only [d, deltaOp_def]; exact continuous_const.mul ((hcm _).sub (hcm _))
          exact integrable_sq_of_abs_le hdc.measurable zero_le_one fun g ↦
            abs_deltaOp_le k.1 (abs_condMagGen_le_one _ _ b j) _
        have hF_int : Integrable (fun g ↦ (deltaOp i (condMagGen B (J_s s g) b j) τ) ^ 2)
            (stdUpperGaussianMeasure n) :=
          integrable_sq_of_abs_le
            (hδ_cont.comp (continuous_const.prodMk continuous_id)).measurable zero_le_one
            fun g ↦ abs_deltaOp_le i (abs_condMagGen_le_one B _ b j) τ
        have hpt : ∀ g : UpperTriIdx n → ℝ, I_k k s g ≤
            ((d true g) ^ 2 + (d false g) ^ 2) / 2 +
              (deltaOp i (condMagGen B (J_s s g) b j) τ) ^ 2 := by
          intro g
          have hsymm_J : (J_s s g).IsSymm :=
            isSymm_scaleRowOutside B i s (isSymm_canonicalSKMatrix 1 V g)
          simp only [I_k, epsOp_def, deltaOp_def]
          rw [condSpinCovGen_eq_one_sub_sq_mul_deltaOp hsymm_J b k.2 hjB hkj
              (Function.update τ i true),
            condSpinCovGen_eq_one_sub_sq_mul_deltaOp hsymm_J b k.2 hjB hkj
              (Function.update τ i false)]
          exact alg_var_step_bound
            (abs_condMagGen_le_one B (J_s s g) b k.1 (Function.update τ i true))
            (abs_condMagGen_le_one B (J_s s g) b k.1 (Function.update τ i false))
        have hd_half_int := ((hd_int true).fun_add (hd_int false)).div_const 2
        calc ∫ g, I_k k s g ∂stdUpperGaussianMeasure n
            ≤ ∫ g, (((d true g) ^ 2 + (d false g) ^ 2) / 2 +
                (deltaOp i (condMagGen B (J_s s g) b j) τ) ^ 2) ∂stdUpperGaussianMeasure n :=
              integral_mono (hIk_int k s) (hd_half_int.fun_add hF_int) hpt
          _ = ((∫ g, (d true g) ^ 2 ∂stdUpperGaussianMeasure n) +
                (∫ g, (d false g) ^ 2 ∂stdUpperGaussianMeasure n)) / 2 + φ s := by
              rw [integral_add hd_half_int hF_int, integral_div,
                integral_add (hd_int true) (hd_int false)]
          _ ≤ (M + M) / 2 + φ s := by
              linarith [hstep k hkj s hs true, hstep k hkj s hs false]
          _ = M + φ s := by ring
      have hMφ_nonneg : 0 ≤ M + φ s := add_nonneg hM (integral_nonneg fun g ↦ sq_nonneg _)
      calc (∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ j),
              2 * s * V i k.1 * (∫ g, I_k k s g ∂stdUpperGaussianMeasure n))
          ≤ ∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ j),
              2 * s * V i k.1 * (M + φ s) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hk_le k hk)
              (mul_nonneg (by linarith [hs.1]) (hV.nonneg i k.1))
        _ = 2 * s * (∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ j), V i k.1) *
              (M + φ s) := by
            rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
        _ ≤ 2 * s * R * (M + φ s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrow (by linarith [hs.1])) hMφ_nonneg
        _ = 2 * s * (R * M + R * φ s) := by ring
    linarith
  have hgron := quad_linear_gronwall_bound (mul_nonneg (by positivity) (hV.nonneg i j))
    hR hφ0 hφ_cont hφ_deriv hineq
  have hφ1 : φ 1 =
      ∫ g, (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b j) τ) ^ 2
        ∂stdUpperGaussianMeasure n := by
    simp only [φ, J_s, B, scaleRowOutside_one]
  rwa [hφ1] at hgron

/-- Core inductive cavity bound for Lemma 6: for every variance profile $V$
dominated entrywise by $t S^{(n)}$, every subset $A \subseteq [n]$, distinct $i, j \notin A$,
deterministic field $b$, and boundary configuration $\tau$,
$\mathbb{E}_g[(\delta_i m_j^{[A \cup \{i\}]}(\tau))^2] \le C_{\mathrm{var}} / K_n$. -/
theorem delta_condMag_sq_le {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) :
    let C_var := (6 * Cs * t + 1) / (2 - Real.exp (t * cRow S))
    ∀ (m : ℕ) {n : ℕ} (_hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℝ}
      (_hV : IsVarianceProfile V) (_hV_le : ∀ a c : Fin n, V a c ≤ t * S n a c)
      {A : Finset (Fin n)} {i j : Fin n} (_hi : i ∉ A) (_hj : j ∉ A) (_hij : i ≠ j)
      (_hcard : (Finset.univ.filter (· ∉ insert j (insert i A))).card = m)
      (b : Fin n → ℝ) (τ : Fin n → Bool),
      ∫ g, (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b j) τ) ^ 2
        ∂stdUpperGaussianMeasure n ≤ C_var / K n := by
  intro C_var
  let R := t * cRow S
  have hR_nonneg : 0 ≤ R := mul_nonneg ht.nonneg hK.cRow_nonneg
  have hexp_lt_two : Real.exp R < 2 := by
    calc Real.exp R < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht.mul_cRow_lt
      _ = 2 := Real.exp_log two_pos
  have hden_pos : 0 < 2 - Real.exp R := sub_pos.mpr hexp_lt_two
  have hC_var_pos : 0 < C_var :=
    div_pos (by nlinarith [hK.cs_pos, ht.nonneg]) hden_pos
  have hC_var_eq : (2 - Real.exp R) * C_var = 6 * Cs * t + 1 :=
    mul_div_cancel₀ _ hden_pos.ne'
  intro m
  induction m with
  | zero =>
      intro n hn V hV hV_le A i j hi hj hij hcard b τ
      have hjB : j ∉ insert i A := by simp [Finset.mem_insert, hij.symm, hj]
      have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
      have hstep0 : ∀ (k : ComplIdx (insert i A)), k.1 ≠ j →
          ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ s₀ : Bool,
            ∫ g, (deltaOp k.1 (condMagGen (insert k.1 (insert i A))
              (scaleRowOutside (insert i A) i s (canonicalSKMatrix 1 V g)) b j)
              (Function.update τ i s₀)) ^ 2 ∂stdUpperGaussianMeasure n ≤ 0 := by
        intro k hkj
        exfalso
        have hmem : k.1 ∈ Finset.univ.filter (· ∉ insert j (insert i A)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_insert, hkj, k.2]⟩
        have hemp := Finset.card_eq_zero.mp hcard
        rw [hemp] at hmem
        exact Finset.notMem_empty k.1 hmem
      have h1 := delta_condMag_step_bound hV hi hjB b τ hR_nonneg le_rfl
        (sum_compl_le_mul_cRow hK ht.nonneg hn hV hV_le (insert i A) i _) hstep0
      have hVij : V i j ≤ t * Cs / K n := by
        calc V i j ≤ t * S n i j := hV_le i j
          _ ≤ t * (Cs * (K n)⁻¹) := mul_le_mul_of_nonneg_left (hK.entry_le hn i j) ht.nonneg
          _ = t * Cs / K n := by ring
      have hexp_ge_one : 1 ≤ Real.exp R := Real.one_le_exp hR_nonneg
      have hnum : 6 * Cs * t ≤ C_var := by nlinarith
      calc ∫ g, (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b j) τ) ^ 2
              ∂stdUpperGaussianMeasure n
          ≤ Real.exp R * (3 * V i j) + (Real.exp R - 1) * 0 := h1
        _ ≤ 2 * (3 * (t * Cs / K n)) := by
            have hnn : 0 ≤ 3 * V i j := mul_nonneg (by positivity) (hV.nonneg i j)
            have hnn2 : 0 ≤ t * Cs / K n :=
              div_nonneg (mul_nonneg ht.nonneg hK.cs_pos.le) hK_pos.le
            nlinarith
        _ = (6 * Cs * t) / K n := by ring
        _ ≤ C_var / K n := div_le_div_of_nonneg_right hnum hK_pos.le
  | succ m ih =>
      intro n hn V hV hV_le A i j hi hj hij hcard b τ
      have hjB : j ∉ insert i A := by simp [Finset.mem_insert, hij.symm, hj]
      have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
      have hM_nonneg : 0 ≤ C_var / K n := div_nonneg hC_var_pos.le hK_pos.le
      have hstep_m : ∀ (k : ComplIdx (insert i A)), k.1 ≠ j →
          ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ s₀ : Bool,
            ∫ g, (deltaOp k.1 (condMagGen (insert k.1 (insert i A))
              (scaleRowOutside (insert i A) i s (canonicalSKMatrix 1 V g)) b j)
              (Function.update τ i s₀)) ^ 2 ∂stdUpperGaussianMeasure n ≤ C_var / K n := by
        intro k hkj s hs s₀
        let V' := scaleRowOutside (insert i A) i (s ^ 2) V
        have hV' : IsVarianceProfile V' :=
          isVarianceProfile_scaleRowOutside (insert i A) i (sq_nonneg s) hV
        have hs_sq_le : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
        have hV'_le : ∀ a c : Fin n, V' a c ≤ t * S n a c :=
          fun a c ↦ (scaleRowOutside_le (insert i A) i hs_sq_le hV a c).trans (hV_le a c)
        have hrew : ∀ g, scaleRowOutside (insert i A) i s (canonicalSKMatrix 1 V g) =
            canonicalSKMatrix 1 V' g :=
          fun g ↦ (canonicalSKMatrix_scaleRowOutside_sq (insert i A) i hs.1.le hV g).symm
        simp_rw [hrew]
        have hk_mem : k.1 ∈ Finset.univ.filter (· ∉ insert j (insert i A)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_insert, hkj, k.2]⟩
        have hset : Finset.univ.filter (· ∉ insert j (insert k.1 (insert i A))) =
            (Finset.univ.filter (· ∉ insert j (insert i A))).erase k.1 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            Finset.mem_insert]
          tauto
        have hcard' : (Finset.univ.filter (· ∉ insert j (insert k.1 (insert i A)))).card = m := by
          rw [hset, Finset.card_erase_of_mem hk_mem, hcard, Nat.add_sub_cancel]
        exact ih hn hV' hV'_le k.2 hjB hkj hcard' b (Function.update τ i s₀)
      have h1 := delta_condMag_step_bound hV hi hjB b τ hR_nonneg hM_nonneg
        (sum_compl_le_mul_cRow hK ht.nonneg hn hV hV_le (insert i A) i _) hstep_m
      have hVij : V i j ≤ t * Cs / K n := by
        calc V i j ≤ t * S n i j := hV_le i j
          _ ≤ t * (Cs * (K n)⁻¹) := mul_le_mul_of_nonneg_left (hK.entry_le hn i j) ht.nonneg
          _ = t * Cs / K n := by ring
      have hnum : 6 * Cs * t + (Real.exp R - 1) * C_var ≤ C_var := by linarith [hC_var_eq]
      calc ∫ g, (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b j) τ) ^ 2
              ∂stdUpperGaussianMeasure n
          ≤ Real.exp R * (3 * V i j) + (Real.exp R - 1) * (C_var / K n) := h1
        _ ≤ 2 * (3 * (t * Cs / K n)) + (Real.exp R - 1) * (C_var / K n) := by
            have hnn : 0 ≤ 3 * V i j := mul_nonneg (by positivity) (hV.nonneg i j)
            nlinarith
        _ = (6 * Cs * t + (Real.exp R - 1) * C_var) / K n := by ring
        _ ≤ C_var / K n := div_le_div_of_nonneg_right hnum hK_pos.le

/-! ### Canonical variance-profile scaling and exported statements of Lemma 6 -/

theorem isVarianceProfile_smul_zeroRowsCols {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Finset (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : IsVarianceProfile S₀) :
    IsVarianceProfile (c • zeroRowsCols A S₀) := by
  rw [isVarianceProfile_iff]
  refine ⟨(zeroRowsCols_isSymm A hS₀.isSymm).smul c, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.smul_apply, zeroRowsCols_apply, smul_eq_mul]
    split_ifs
    · exact mul_nonneg hc le_rfl
    · exact mul_nonneg hc (hS₀.nonneg i j)
  · simp [Matrix.smul_apply, zeroRowsCols_apply, hS₀.diag_zero i]

theorem smul_zeroRowsCols_le {n : ℕ} {u t : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (A : Finset (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : IsVarianceProfile S₀) (a c : Fin n) :
    ((u * t) • zeroRowsCols A S₀) a c ≤ t * S₀ a c := by
  simp only [Matrix.smul_apply, zeroRowsCols_apply, smul_eq_mul]
  split_ifs
  · rw [mul_zero]; exact mul_nonneg ht (hS₀.nonneg a c)
  · calc (u * t) * S₀ a c = u * (t * S₀ a c) := by ring
      _ ≤ 1 * (t * S₀ a c) :=
          mul_le_mul_of_nonneg_right hu.2 (mul_nonneg ht (hS₀.nonneg a c))
      _ = t * S₀ a c := one_mul _

theorem canonicalSKMatrix_smul_zeroRowsCols {n : ℕ} {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (A : Finset (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : IsVarianceProfile S₀)
    (g : UpperTriIdx n → ℝ) :
    Real.sqrt u • zeroRowsCols A (canonicalSKMatrix t S₀ g) =
      canonicalSKMatrix 1 ((u * t) • zeroRowsCols A S₀) g := by
  have hVP := isVarianceProfile_smul_zeroRowsCols (mul_nonneg hu ht) A hS₀
  ext a c
  rcases eq_or_ne a c with rfl | hac
  · simp [Matrix.smul_apply, zeroRowsCols_apply]
  · rw [canonicalSKMatrix_apply_ne 1 hVP.isSymm g hac]
    simp only [Matrix.smul_apply, zeroRowsCols_apply, smul_eq_mul, one_mul]
    split_ifs with hmem
    · simp
    · rw [canonicalSKMatrix_apply_ne t hS₀.isSymm g hac, ← mul_assoc,
        ← Real.sqrt_mul hu, mul_assoc]

theorem continuous_interpCavitySpinCov_pair {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    (h : ℝ) {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      interpCavitySpinCov u A p.1 h p.2 i j := by
  simp_rw [interpCavitySpinCov_eq_reduced u _ h _ hi hj, isingSpinCov_singleton_eq]
  have hJ : ∀ r s : ComplIdx A, Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      reducedCoupling u A p.1 r s := by
    intro r s; simp only [reducedCoupling_apply]
    exact continuous_const.mul
      ((continuous_apply s.1).comp ((continuous_apply r.1).comp continuous_fst))
  have hb : ∀ r : ComplIdx A, Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      reducedField u A h p.2 r := by
    intro r; simp only [reducedField_apply]
    exact continuous_const.add (continuous_const.mul ((continuous_apply r.1).comp continuous_snd))
  exact (continuous_isingExpect_param hJ hb _).sub
    ((continuous_isingExpect_param hJ hb _).mul (continuous_isingExpect_param hJ hb _))

theorem abs_interpCavitySpinCov_le_two {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) :
    |interpCavitySpinCov u A W h η i j| ≤ 2 := by
  rw [← condSpinCovGen_eq_reduced u W h η hi hj (fun _ ↦ false)]
  exact abs_condSpinCovGen_le_two _ _ hi hj _

theorem integral_canonical_le_of_interpolated {n : ℕ} {t : ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (ht : 0 ≤ t) (hS : IsVarianceProfile S)
    {q : Fin n → ℝ} (hq : ∀ r : Fin n, 0 ≤ q r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S q P W η)
    {F : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ}
    (hF_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F p.1 p.2)
    {M : ℝ} (hF_bdd : ∀ W₀ η₀, |F W₀ η₀| ≤ M)
    {B : ℝ} (hcanon : ∀ ξ : Fin n → ℝ,
      ∫ g : UpperTriIdx n → ℝ,
        F (canonicalSKMatrix t S g) (canonicalSKField q ξ) ∂stdUpperGaussianMeasure n ≤ B) :
    ∫ ω, F (W ω) (η ω) ∂P ≤ B := by
  have hlaw := hI.hasLaw_canonical ht hS hq
  let Φ : (UpperTriIdx n → ℝ) × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
    Prod.map (canonicalSKMatrix t S) (canonicalSKField q)
  have hΦ_meas : Measurable Φ :=
    (measurable_canonicalSKMatrix t S).prodMap (measurable_canonicalSKField q)
  let Fp : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) → ℝ := fun p ↦ F p.1 p.2
  have htrans : ∫ ω, F (W ω) (η ω) ∂P =
      ∫ p, Fp (Φ p) ∂((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
    change ∫ ω, (Fp ∘ fun ω' ↦ (W ω', η ω')) ω ∂P = _
    rw [hlaw.integral_comp hF_cont.measurable.aestronglyMeasurable,
      integral_map hΦ_meas.aemeasurable hF_cont.measurable.aestronglyMeasurable]
  have hFΦ_int : Integrable (Fp ∘ Φ)
      ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) :=
    Integrable.of_bound (hF_cont.measurable.comp hΦ_meas).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hF_bdd _ _).trans (le_max_left M 0))
  rw [htrans, show (fun p ↦ Fp (Φ p)) = Fp ∘ Φ from rfl, integral_prod_symm _ hFΦ_int]
  calc ∫ ξ, (∫ g, (Fp ∘ Φ) (g, ξ) ∂stdUpperGaussianMeasure n) ∂stdFieldGaussianMeasure n
      ≤ ∫ _ξ, B ∂stdFieldGaussianMeasure n :=
        integral_mono hFΦ_int.integral_prod_right (integrable_const B) hcanon
    _ = B := by simp

/-- **Lemma 6** (cavity form): Under Assumptions 1 and 2 (including $t = 0$), there exists
$C > 0$ depending only on $\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$, and $t$ such that for
all $n > 0$, $u \in [0, 1]$, $q \in \mathbb{R}_+^n$, $(W, \eta)$ satisfying
`IsInterpolatedSKField t (S n) q P W η`, $A \subseteq [n]$, and distinct $i, j \notin A$,
$\mathbb{E}[m_{(A), ij}^2] \le C / K_n$. -/
theorem lemma_var_cavity {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η)
      (A : Finset (Fin n)) {i j : Fin n} (_hi : i ∉ A) (_hj : j ∉ A) (_hij : i ≠ j),
      ∫ ω, (interpCavitySpinCov u A (W ω) h (η ω) i j) ^ 2 ∂P ≤ C / K n := by
  let C_var := (6 * Cs * t + 1) / (2 - Real.exp (t * cRow S))
  have hexp_lt_two : Real.exp (t * cRow S) < 2 := by
    calc Real.exp (t * cRow S) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht.mul_cRow_lt
      _ = 2 := Real.exp_log two_pos
  have hC_pos : 0 < C_var :=
    div_pos (by nlinarith [hK.cs_pos, ht.nonneg]) (sub_pos.mpr hexp_lt_two)
  refine ⟨C_var, hC_pos, fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI A {i j} hi hj hij ↦ ?_⟩
  have hS_vp := hK.isVarianceProfile hn
  refine integral_canonical_le_of_interpolated ht.nonneg hS_vp hq hI
    (F := fun W₀ η₀ ↦ (interpCavitySpinCov u A W₀ h η₀ i j) ^ 2)
    ((continuous_interpCavitySpinCov_pair u h hi hj).pow 2) (M := 4)
    (fun W₀ η₀ ↦ by
      rw [abs_pow]
      calc |interpCavitySpinCov u A W₀ h η₀ i j| ^ 2
          ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
            (abs_interpCavitySpinCov_le_two u W₀ h η₀ hi hj) 2
        _ = 4 := by norm_num)
    (fun ξ ↦ ?_)
  let V := (u * t) • zeroRowsCols A (S n)
  have hV : IsVarianceProfile V :=
    isVarianceProfile_smul_zeroRowsCols (mul_nonneg hu.1 ht.nonneg) A hS_vp
  have hV_le : ∀ a c : Fin n, V a c ≤ t * S n a c := smul_zeroRowsCols_le hu ht.nonneg A hS_vp
  let b₀ : Fin n → ℝ :=
    fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else canonicalSKField q ξ r)
  let τ₀ : Fin n → Bool := fun _ ↦ false
  have hjB : j ∉ insert i A := by simp [Finset.mem_insert, hij.symm, hj]
  have hpt_le : ∀ g : UpperTriIdx n → ℝ,
      (interpCavitySpinCov u A (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) i j) ^ 2 ≤
        (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b₀ j) τ₀) ^ 2 := by
    intro g
    rw [← condSpinCovGen_eq_reduced u _ h _ hi hj τ₀,
      canonicalSKMatrix_smul_zeroRowsCols hu.1 ht.nonneg A hS_vp g]
    exact condSpinCovGen_sq_le_deltaOp_sq (isSymm_canonicalSKMatrix 1 V g) b₀ hi hj hij τ₀
  have hdom_int : Integrable
      (fun g ↦ (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b₀ j) τ₀) ^ 2)
      (stdUpperGaussianMeasure n) := by
    have hcm : ∀ τ₁, Continuous fun g ↦
        condMagGen (insert i A) (canonicalSKMatrix 1 V g) b₀ j τ₁ :=
      fun τ₁ ↦ continuous_condMagGen_param (insert i A)
        (continuous_canonicalSKMatrix_entry 1 V) hjB τ₁
    have hdc : Continuous fun g ↦
        deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b₀ j) τ₀ := by
      simp only [deltaOp_def]; exact continuous_const.mul ((hcm _).sub (hcm _))
    exact integrable_sq_of_abs_le hdc.measurable zero_le_one fun g ↦
      abs_deltaOp_le i (abs_condMagGen_le_one _ _ b₀ j) τ₀
  have hslice_int : Integrable
      (fun g ↦ (interpCavitySpinCov u A (canonicalSKMatrix t (S n) g) h
        (canonicalSKField q ξ) i j) ^ 2) (stdUpperGaussianMeasure n) := by
    have hm : Measurable fun g : UpperTriIdx n → ℝ ↦
        interpCavitySpinCov u A (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) i j :=
      (continuous_interpCavitySpinCov_pair u h hi hj).measurable.comp
        ((measurable_canonicalSKMatrix t (S n)).prodMk measurable_const)
    exact integrable_sq_of_abs_le hm (by positivity) (M := 2) fun g ↦
      abs_interpCavitySpinCov_le_two u _ h _ hi hj
  calc ∫ g, (interpCavitySpinCov u A (canonicalSKMatrix t (S n) g) h
            (canonicalSKField q ξ) i j) ^ 2 ∂stdUpperGaussianMeasure n
      ≤ ∫ g, (deltaOp i (condMagGen (insert i A) (canonicalSKMatrix 1 V g) b₀ j) τ₀) ^ 2
          ∂stdUpperGaussianMeasure n := integral_mono hslice_int hdom_int hpt_le
    _ ≤ C_var / K n := delta_condMag_sq_le hK ht _ hn hV hV_le hi hj hij rfl b₀ τ₀

/-- **Lemma 6** (`arxiv.tex`, lines 688--694): Under Assumptions 1 and 2 (including $t = 0$),
there exists $C > 0$ depending only on
$\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$, and $t$ such that for all $n > 0$,
$u \in [0, 1]$, $q \in \mathbb{R}_+^n$, $(W, \eta)$ satisfying `IsInterpolatedSKField`, and
distinct $i, j \in [n]$, $\mathbb{E}[m_{ij}^2] \le C / K_n$. -/
theorem lemma_var {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η)
      {i j : Fin n} (_hij : i ≠ j),
      ∫ ω, (interpSpinCov u (W ω) h (η ω) i j) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨C, hC, hbound⟩ := lemma_var_cavity hK ht h
  refine ⟨C, hC, fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI {i j} hij ↦ ?_⟩
  simpa [interpSpinCov_eq_cavitySpinCov_empty] using
    hbound hn hu hq hI ∅ (Finset.notMem_empty i) (Finset.notMem_empty j) hij

/-- Zero external field realization extending any `IsSKMatrix t S P W` to
`IsInterpolatedSKField t S 0 P W (fun _ _ ↦ 0)`. -/
theorem isInterpolatedSKField_zero_field {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W) :
    IsInterpolatedSKField t S 0 P W (fun _ _ ↦ 0) := by
  have hprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [isInterpolatedSKField_def]
  refine ⟨hW, indepFun_const_right W 0, ?_, fun r ↦ ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    have hconst : ∀ r ∈ s, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r = Set.univ ∨
        (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r = ∅ := by
      intro r _
      by_cases h0 : (0 : ℝ) ∈ sets r
      · left; ext ω; simp [h0]
      · right; ext ω; simp [h0]
    by_cases hex : ∃ r ∈ s, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r = ∅
    · obtain ⟨r₀, hr₀, hrem⟩ := hex
      have hinter : (⋂ r ∈ s, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have : ω ∈ (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r₀ := hmem r₀ hr₀
        rw [hrem] at this
        exact this
      rw [hinter, measure_empty]
      symm
      refine Finset.prod_eq_zero hr₀ ?_
      rw [hrem, measure_empty]
    · push Not at hex
      have hall : ∀ r ∈ s, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r = Set.univ :=
        fun r hr ↦ (hconst r hr).resolve_right (Set.nonempty_iff_ne_empty.mp (hex r hr))
      have hinter : (⋂ r ∈ s, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets r) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
        intro r hr; rw [hall r hr]; exact Set.mem_univ ω
      rw [hinter, measure_univ]
      symm
      refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [hall r hr, measure_univ]
  · simp only [Pi.zero_apply, Real.toNNReal_zero, gaussianReal_zero_var]
    exact { aemeasurable := aemeasurable_const
            map_eq := by simp [Measure.map_const] }

/-- Pure-$W$ specialization of Lemma 6 (`u = 1`) for any `IsSKMatrix t (S n) P W`. -/
theorem lemma_var_sk {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} (_hW : IsSKMatrix t (S n) P W)
      {i j : Fin n} (_hij : i ≠ j),
      ∫ ω, (skSpinCov (W ω) h i j) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨C, hC, hbound⟩ := lemma_var hK ht h
  refine ⟨C, hC, fun {n} hn {Ω} _ {P} {W} hW {i j} hij ↦ ?_⟩
  have hI := isInterpolatedSKField_zero_field hW
  have hcov : ∀ ω : Ω, skSpinCov (W ω) h i j = interpSpinCov 1 (W ω) h (fun _ ↦ 0) i j := by
    intro ω
    rw [skSpinCov_def, interpSpinCov_apply, Real.sqrt_one, one_smul]
    congr 1; ext r; simp [interpField_apply]
  simp_rw [hcov]
  exact hbound hn ⟨zero_le_one, le_rfl⟩ (fun _ ↦ le_rfl) hI hij

end Papers.arxiv_2604_25535
