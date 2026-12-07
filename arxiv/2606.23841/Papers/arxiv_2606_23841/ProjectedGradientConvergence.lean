module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2606_23841.ProjectedGradientFitting

/-!
# Projected Gradient Descent Convergence for Fixed-x Bézier Fitting

Formalization of Algorithm 1 and its sublinear $\mathcal{O}(1/N)$
(equivalently $N = \mathcal{O}(1/\varepsilon)$) convergence guarantee at step-size
$\eta = 1 / \beta$ from Section 3.3 of Leiva, Medaglia, and Zuluaga
(`arXiv:2606.23841v1`), together with an explicit degree-$2$ non-vacuity witness.

## Main declarations

- **PGD and $O(1/N)$ convergence**: `bezierPgdStep`, `bezierPgdStep_eq_extendEndpoints`,
  `bezierPgdIter`, `proximalMap_erealIndicator_eq_metricProj`, `bezierPgdStep_eq_proxGradStep`,
  `bezierPgdIter_eq_proxGradIter`, `bezierFixedXMseObj_bezierPgdIter_succ_le`,
  `bezierFixedXMseObj_bezierPgdIter_sub_le_of_stepsize`,
  `bezierFixedXMseObj_bezierPgdIter_sub_le`,
  `bezierFixedXMseObj_bezierPgdIter_sub_le_of_isMinOn`,
  `bezierFixedXMseObj_bezierPgdIter_sub_le_eps`,
  `exists_isMinOn_and_bezierPgdIter_sub_le`.
- **Witness**: `witnessSample`, `witnessParams`, `witnessCtrlX`, `witnessInitZ`, `witnessOptZ`,
  `bezierFixedXMse_fin2_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 3.3):
- Algorithm 1 (`main.tex:377-392`): `bezierPgdStep`, `bezierPgdStep_eq_extendEndpoints`,
  `bezierPgdIter`, `bezierPgdIter_eq_proxGradIter`, `bezierFixedXMseObj_bezierPgdIter_succ_le`,
  `bezierFixedXMseObj_bezierPgdIter_sub_le`, `bezierFixedXMseObj_bezierPgdIter_sub_le_eps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Optimization Polynomial ProbabilityTheory
open scoped InnerProductSpace NNReal Topology

/-! ### Projected gradient descent and sublinear convergence -/

section ProjectedGradientDescent

/-- Single projected gradient descent update
$\mathbf{z}^{k+1} = \Pi_{\mathcal{C}_z}(\mathbf{z}^k - \eta \nabla f(\mathbf{z}^k))$. -/
@[expose]
noncomputable def bezierPgdStep {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  metricProj (bezierMonotoneZ n) (z - η • bezierFixedXMseGrad X n t z)

/-- Definitional unfolding of `bezierPgdStep`. -/
theorem bezierPgdStep_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierPgdStep X n t η z =
      metricProj (bezierMonotoneZ n) (z - η • bezierFixedXMseGrad X n t z) := rfl

/-- Evaluation of `bezierPgdStep` as projection onto `monotoneEndpointSet n 0 1`. -/
theorem bezierPgdStep_apply {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) : bezierPgdStep X n t η z =
      metricProj (monotoneEndpointSet n 0 1) (z - η • bezierFixedXMseGrad X n t z) := by
  rw [bezierPgdStep_def, bezierMonotoneZ_def]

/-- For `1 ≤ n`, `bezierPgdStep` lands in `bezierMonotoneZ n`. -/
theorem bezierPgdStep_mem_bezierMonotoneZ {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (η : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierPgdStep X n t η z ∈ bezierMonotoneZ n := by
  rw [bezierPgdStep_def]
  exact metricProj_mem (nonempty_bezierMonotoneZ hn) (isClosed_bezierMonotoneZ n)
    (convex_bezierMonotoneZ n) _

/-- Reduction of a PGD step onto `bezierMonotoneZ n` (`1 ≤ n`) to `(n - 1)`-variable bounded
isotonic regression on `[0, 1]` with endpoints pinned to `0` and `1`. -/
theorem bezierPgdStep_eq_extendEndpoints {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (η : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierPgdStep X n t η z = extendEndpoints 0 1 (metricProj (isotonicBoxSet (n - 1) 0 1)
      (interiorCoords (z - η • bezierFixedXMseGrad X n t z))) := by
  rw [bezierPgdStep_apply]
  exact metricProj_monotoneEndpointSet_eq_extendEndpoints hn (by norm_num : (0 : ℝ) ≤ 1) _

/-- Sequence of iterates produced by projected gradient descent starting from `z0`. -/
@[expose]
noncomputable def bezierPgdIter {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1))) : ℕ → EuclideanSpace ℝ (Fin (n + 1))
  | 0 => z0
  | k + 1 => bezierPgdStep X n t η (bezierPgdIter X n t η z0 k)

/-- Recursive characterization of `bezierPgdIter`. -/
theorem bezierPgdIter_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) : bezierPgdIter X n t η z0 k =
      Nat.casesOn k z0 (fun j ↦ bezierPgdStep X n t η (bezierPgdIter X n t η z0 j)) := by
  cases k <;> rfl

/-- Initial iterate `bezierPgdIter X n t η z0 0 = z0`. -/
@[simp, grind =]
theorem bezierPgdIter_zero {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1))) : bezierPgdIter X n t η z0 0 = z0 := rfl

/-- Successor update `bezierPgdIter X n t η z0 (k + 1) = bezierPgdStep X n t η (...)`. -/
@[simp, grind =]
theorem bezierPgdIter_succ {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (η : ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    bezierPgdIter X n t η z0 (k + 1) = bezierPgdStep X n t η (bezierPgdIter X n t η z0 k) := rfl

/-- For `1 ≤ n` and `1 ≤ k`, `bezierPgdIter X n t η z0 k ∈ bezierMonotoneZ n`. -/
theorem bezierPgdIter_mem_bezierMonotoneZ_of_one_le {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (η : ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1)))
    {k : ℕ} (hk : 1 ≤ k) : bezierPgdIter X n t η z0 k ∈ bezierMonotoneZ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bezierPgdIter_succ]; exact bezierPgdStep_mem_bezierMonotoneZ hn X t η _

/-- When `1 ≤ n` and `z0 ∈ bezierMonotoneZ n`, every iterate belongs to `bezierMonotoneZ n`. -/
theorem bezierPgdIter_mem_bezierMonotoneZ {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (η : ℝ) {z0 : EuclideanSpace ℝ (Fin (n + 1))}
    (hz0 : z0 ∈ bezierMonotoneZ n) (k : ℕ) :
    bezierPgdIter X n t η z0 k ∈ bezierMonotoneZ n := by
  cases k with
  | zero => simpa using hz0
  | succ j => exact bezierPgdIter_mem_bezierMonotoneZ_of_one_le hn X t η z0 (Nat.le_add_left 1 j)

private lemma isProper_erealIndicator {H : Type*} {Ω : Set H} (hne : Ω.Nonempty) :
    TauCeti.IsProper (erealIndicator Ω) := by
  rw [TauCeti.isProper_iff]; obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨erealIndicator_ne_bot Ω, x₀, by simp [hx₀]⟩

private lemma lowerSemicontinuous_erealIndicator {H : Type*} [TopologicalSpace H] {Ω : Set H}
    (hclosed : IsClosed Ω) : LowerSemicontinuous (erealIndicator Ω) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  · by_cases hy0 : 0 ≤ y
    · exact (show erealIndicator Ω ⁻¹' Set.Iic y = Ω by
        ext x; by_cases hx : x ∈ Ω <;> simp [hx, hy0, hy_top]).symm ▸ hclosed
    · exact (show erealIndicator Ω ⁻¹' Set.Iic y = ∅ by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        intro hle; by_cases hx : x ∈ Ω
        · rw [erealIndicator_of_mem hx] at hle; exact hy0 hle
        · rw [erealIndicator_of_notMem hx] at hle; exact hy_top (top_le_iff.mp hle)).symm ▸
        isClosed_empty

private lemma convex_epigraph_erealIndicator {H : Type*} [AddCommMonoid H] [SMul ℝ H] {Ω : Set H}
    (hconv : Convex ℝ Ω) : Convex ℝ {p : H × ℝ | erealIndicator Ω p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab; simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hmem : ∀ p : H × ℝ, erealIndicator Ω p.1 ≤ (p.2 : EReal) → p.1 ∈ Ω := fun p hp ↦ by
    by_contra hnot; rw [erealIndicator_of_notMem hnot, top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hx₁ := hmem p₁ hp₁; have hx₂ := hmem p₂ hp₂
  rw [erealIndicator_of_mem hx₁, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁
  rw [erealIndicator_of_mem hx₂, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₂
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    erealIndicator_of_mem (hconv hx₁ hx₂ ha hb hab), ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)

/-- Proximal operator of `erealIndicator Ω` on a nonempty closed convex set `Ω` in a Hilbert
space equals `Optimization.metricProj Ω` for every `0 < γ`. -/
theorem proximalMap_erealIndicator_eq_metricProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {γ : ℝ≥0} (hγ : 0 < γ) (x : H) :
    TauCeti.proximalMap (erealIndicator Ω) γ x = metricProj Ω x := by
  have hprop := isProper_erealIndicator hne; have hepi := convex_epigraph_erealIndicator hconv
  have hlsc := lowerSemicontinuous_erealIndicator hclosed; symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hγ,
    ← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone,
    mem_normalCone_iff]
  refine ⟨metricProj_mem hne hclosed hconv x, fun y hy ↦ ?_⟩
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg γ))
    (inner_sub_metricProj_le_zero hne hclosed hconv x hy)

/-- Bridge between `bezierPgdStep` and `TauCeti.proxGradStep`. -/
theorem bezierPgdStep_eq_proxGradStep {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : bezierPgdStep X n t (γ : ℝ) z =
      TauCeti.proxGradStep (bezierFixedXMseGrad X n t)
        (erealIndicator (bezierMonotoneZ n)) γ z := by
  rw [bezierPgdStep_def, TauCeti.proxGradStep_def,
    proximalMap_erealIndicator_eq_metricProj (nonempty_bezierMonotoneZ hn)
      (isClosed_bezierMonotoneZ n) (convex_bezierMonotoneZ n) hγ]

/-- Bridge between `bezierPgdIter` and `TauCeti.proxGradIter`. -/
theorem bezierPgdIter_eq_proxGradIter {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (z0 : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) : bezierPgdIter X n t (γ : ℝ) z0 k =
      TauCeti.proxGradIter (bezierFixedXMseGrad X n t)
        (erealIndicator (bezierMonotoneZ n)) γ z0 k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [bezierPgdIter_succ, TauCeti.proxGradIter_succ, ih, bezierPgdStep_eq_proxGradStep hn X t hγ]

private lemma compositeObj_erealIndicator_eq {H : Type*} (f : H → ℝ) (Ω : Set H) (z : H) :
    TauCeti.compositeObj f (erealIndicator Ω) z = f z := by
  rw [TauCeti.compositeObj_def]; by_cases hz : z ∈ Ω <;> simp [hz]

/-- Monotone objective decrease along projected gradient descent iterates for step-sizes
`0 < η ≤ 1 / bezierFixedXMseSmoothConst n t` when starting in `bezierMonotoneZ n`. -/
theorem bezierFixedXMseObj_bezierPgdIter_succ_le {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / bezierFixedXMseSmoothConst n t)
    {z0 : EuclideanSpace ℝ (Fin (n + 1))} (hz0 : z0 ∈ bezierMonotoneZ n) (k : ℕ) :
    bezierFixedXMseObj X n t (bezierPgdIter X n t η z0 (k + 1)) ≤
      bezierFixedXMseObj X n t (bezierPgdIter X n t η z0 k) := by
  let γ : ℝ≥0 := ⟨η, hη_pos.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp hη_pos; have hη_eq : (γ : ℝ) = η := rfl
  have hγL : (γ : ℝ) * bezierFixedXMseSmoothConst n t ≤ 1 := by
    rw [hη_eq, ← le_div_iff₀ (bezierFixedXMseSmoothConst_pos n t)]; exact hη_le
  have hsmooth := (hasLipschitzGrad_bezierFixedXMseObj X n t).apply_le_add_inner_add_div_norm_sq
  have hprop := isProper_erealIndicator (nonempty_bezierMonotoneZ hn)
  have hlsc := lowerSemicontinuous_erealIndicator (isClosed_bezierMonotoneZ n)
  have hepi := convex_epigraph_erealIndicator (convex_bezierMonotoneZ n)
  rw [← hη_eq, bezierPgdIter_eq_proxGradIter hn X t hγ z0 (k + 1),
    bezierPgdIter_eq_proxGradIter hn X t hγ z0 k,
    ← compositeObj_erealIndicator_eq (bezierFixedXMseObj X n t) (bezierMonotoneZ n),
    ← compositeObj_erealIndicator_eq (bezierFixedXMseObj X n t) (bezierMonotoneZ n)]
  cases k with
  | zero =>
    rw [TauCeti.proxGradIter_succ, TauCeti.proxGradIter_zero]
    have hstep := TauCeti.compositeObj_proxGradStep_le hprop hlsc hepi hγ hsmooth
      (by simp [hz0] : erealIndicator (bezierMonotoneZ n) z0 ≠ ⊤)
    have hdrop : 0 ≤ (γ : ℝ) * (1 - (γ : ℝ) * bezierFixedXMseSmoothConst n t / 2) *
        ‖TauCeti.gradMapping (bezierFixedXMseGrad X n t)
          (erealIndicator (bezierMonotoneZ n)) γ z0‖ ^ 2 :=
      mul_nonneg (mul_nonneg (NNReal.coe_nonneg γ) (by linarith)) (sq_nonneg _)
    linarith
  | succ j =>
    exact TauCeti.compositeObj_proxGradIter_succ_le hprop hlsc hepi hγ hsmooth hγL z0
      (Nat.le_add_left 1 j)

/-- Sublinear $\mathcal{O}(1/N)$ convergence rate of PGD for any step-size $0 < \eta \le 1 / \beta$
and any feasible reference point $\mathbf{z}^* \in \mathcal{C}_z$. -/
theorem bezierFixedXMseObj_bezierPgdIter_sub_le_of_stepsize {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / bezierFixedXMseSmoothConst n t)
    (z0 : EuclideanSpace ℝ (Fin (n + 1))) {zStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hzStar : zStar ∈ bezierMonotoneZ n) {N : ℕ} (hN : 1 ≤ N) :
    bezierFixedXMseObj X n t (bezierPgdIter X n t η z0 N) - bezierFixedXMseObj X n t zStar ≤
      ‖z0 - zStar‖ ^ 2 / (2 * η * (N : ℝ)) := by
  let γ : ℝ≥0 := ⟨η, hη_pos.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp hη_pos; have hη_eq : (γ : ℝ) = η := rfl
  have hγL : (γ : ℝ) * bezierFixedXMseSmoothConst n t ≤ 1 := by
    rw [hη_eq, ← le_div_iff₀ (bezierFixedXMseSmoothConst_pos n t)]; exact hη_le
  have hsmooth := (hasLipschitzGrad_bezierFixedXMseObj X n t).apply_le_add_inner_add_div_norm_sq
  have hf_conv : ∀ x z, bezierFixedXMseObj X n t x + ⟪bezierFixedXMseGrad X n t x, z - x⟫_ℝ ≤
      bezierFixedXMseObj X n t z := fun x z ↦
    (convexOn_univ_bezierFixedXMseObj X n t).add_inner_le_of_hasFDerivAt
      (hasFDerivAt_bezierFixedXMseObj X n t x) z
  rw [← hη_eq, bezierPgdIter_eq_proxGradIter hn X t hγ z0 N,
    ← compositeObj_erealIndicator_eq (bezierFixedXMseObj X n t) (bezierMonotoneZ n),
    ← compositeObj_erealIndicator_eq (bezierFixedXMseObj X n t) (bezierMonotoneZ n) zStar]
  exact TauCeti.compositeObj_proxGradIter_sub_le
    (isProper_erealIndicator (nonempty_bezierMonotoneZ hn))
    (lowerSemicontinuous_erealIndicator (isClosed_bezierMonotoneZ n))
    (convex_epigraph_erealIndicator (convex_bezierMonotoneZ n))
    hγ hsmooth hf_conv hγL z0 (by simp [hzStar]) hN

/-- Exact $\mathcal{O}(1/N)$ sublinear convergence rate at constant step-size $\eta = 1/\beta$. -/
theorem bezierFixedXMseObj_bezierPgdIter_sub_le {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1)))
    {zStar : EuclideanSpace ℝ (Fin (n + 1))} (hzStar : zStar ∈ bezierMonotoneZ n)
    {N : ℕ} (hN : 1 ≤ N) :
    bezierFixedXMseObj X n t (bezierPgdIter X n t (1 / bezierFixedXMseSmoothConst n t) z0 N) -
        bezierFixedXMseObj X n t zStar ≤
      bezierFixedXMseSmoothConst n t * ‖z0 - zStar‖ ^ 2 / (2 * (N : ℝ)) := by
  have hβ_pos : 0 < bezierFixedXMseSmoothConst n t := bezierFixedXMseSmoothConst_pos n t
  have hrate := bezierFixedXMseObj_bezierPgdIter_sub_le_of_stepsize hn X t
    (one_div_pos.mpr hβ_pos) le_rfl z0 hzStar hN
  refine hrate.trans_eq ?_
  have hβ_ne : bezierFixedXMseSmoothConst n t ≠ 0 := hβ_pos.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Suboptimality gap bound at a constrained global minimizer `zStar` on `bezierMonotoneZ n`. -/
theorem bezierFixedXMseObj_bezierPgdIter_sub_le_of_isMinOn {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1)))
    {zStar : EuclideanSpace ℝ (Fin (n + 1))} (hzStar : zStar ∈ bezierMonotoneZ n)
    (hmin : IsMinOn (bezierFixedXMseObj X n t) (bezierMonotoneZ n) zStar)
    {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ bezierFixedXMseObj X n t
        (bezierPgdIter X n t (1 / bezierFixedXMseSmoothConst n t) z0 N) -
        bezierFixedXMseObj X n t zStar ∧
      bezierFixedXMseObj X n t
        (bezierPgdIter X n t (1 / bezierFixedXMseSmoothConst n t) z0 N) -
        bezierFixedXMseObj X n t zStar ≤
      bezierFixedXMseSmoothConst n t * ‖z0 - zStar‖ ^ 2 / (2 * (N : ℝ)) :=
  ⟨sub_nonneg.mpr (hmin (bezierPgdIter_mem_bezierMonotoneZ_of_one_le hn X t _ z0 hN)),
    bezierFixedXMseObj_bezierPgdIter_sub_le hn X t z0 hzStar hN⟩

/-- Explicit $\varepsilon$-accuracy iteration complexity: $N = \mathcal{O}(1/\varepsilon)$ PGD
iterations with constant step-size $\eta = 1/\beta$ suffice for
$f(\mathbf{z}^N) - f(\mathbf{z}^*) \le \varepsilon$. -/
theorem bezierFixedXMseObj_bezierPgdIter_sub_le_eps {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1)))
    {zStar : EuclideanSpace ℝ (Fin (n + 1))} (hzStar : zStar ∈ bezierMonotoneZ n)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    (hN_eps : bezierFixedXMseSmoothConst n t * ‖z0 - zStar‖ ^ 2 / (2 * ε) ≤ (N : ℝ)) :
    bezierFixedXMseObj X n t (bezierPgdIter X n t (1 / bezierFixedXMseSmoothConst n t) z0 N) -
        bezierFixedXMseObj X n t zStar ≤ ε := by
  have hrate := bezierFixedXMseObj_bezierPgdIter_sub_le hn X t z0 hzStar hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : bezierFixedXMseSmoothConst n t * ‖z0 - zStar‖ ^ 2 / (2 * (N : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hN_eps ⊢; linarith
  exact hrate.trans hle

/-- Joint existence of a constrained minimizer $\mathbf{z}^* \in \mathcal{C}_z$ and global
$\mathcal{O}(1/N)$ convergence rate from any initial $\mathbf{z}^0$. -/
theorem exists_isMinOn_and_bezierPgdIter_sub_le {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (X : Fin m → ℝ) (t : Fin m → ℝ) (z0 : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ zStar ∈ bezierMonotoneZ n,
      IsMinOn (bezierFixedXMseObj X n t) (bezierMonotoneZ n) zStar ∧
      ∀ N : ℕ, 1 ≤ N →
        0 ≤ bezierFixedXMseObj X n t
            (bezierPgdIter X n t (1 / bezierFixedXMseSmoothConst n t) z0 N) -
            bezierFixedXMseObj X n t zStar ∧
          bezierFixedXMseObj X n t
            (bezierPgdIter X n t (1 / bezierFixedXMseSmoothConst n t) z0 N) -
            bezierFixedXMseObj X n t zStar ≤
          bezierFixedXMseSmoothConst n t * ‖z0 - zStar‖ ^ 2 / (2 * (N : ℝ)) := by
  obtain ⟨zStar, hzStar, hmin⟩ := exists_isMinOn_bezierFixedXMseObj X hn t
  exact ⟨zStar, hzStar, hmin, fun N hN ↦
    bezierFixedXMseObj_bezierPgdIter_sub_le_of_isMinOn hn X t z0 hzStar hmin hN⟩

end ProjectedGradientDescent

/-! ### Concrete intended-domain non-vacuity witness -/

section Witness

/-- Concrete sample `X = (0, 1/2, 1)` on `Fin 3`. -/
@[expose]
noncomputable def witnessSample : Fin 3 → ℝ := ![(0 : ℝ), 1 / 2, 1]

/-- Concrete parameter vector `t = (0, 1/2, 1)` on `Fin 3`. -/
@[expose]
noncomputable def witnessParams : Fin 3 → ℝ := ![(0 : ℝ), 1 / 2, 1]

/-- Concrete degree-2 $x$-control points `(0, 1/2, 1)` generating $P_x(s) = s$. -/
@[expose]
noncomputable def witnessCtrlX : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1]

/-- Concrete feasible initial $z$-control points `(0, 0, 1) ∈ bezierMonotoneZ 2`. -/
@[expose]
noncomputable def witnessInitZ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 0, 1]

/-- Exact constrained global minimizer `(0, 5/6, 1) ∈ bezierMonotoneZ 2` for the witness. -/
@[expose]
noncomputable def witnessOptZ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 5 / 6, 1]

private lemma bezierCoord_witnessCtrlX (s : ℝ) : bezierCoord 2 witnessCtrlX s = s := by
  rw [bezierCoord_apply, Fin.sum_univ_three]
  simp only [witnessCtrlX, WithLp.ofLp_toLp, bernsteinPolynomial, Fin.val_zero, Fin.val_one,
    Fin.val_two, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  norm_num [Nat.choose]; ring

private lemma empiricalCdfVec_witnessSample (j : Fin 3) :
    empiricalCdfVec witnessSample j = ((j : ℕ) + 1 : ℝ) / 3 := by
  rw [empiricalCdfVec_apply, empiricalCdfOfFintype_fin_eq_sum_ite, Fin.sum_univ_three]
  fin_cases j <;> simp [witnessSample] <;> norm_num

private lemma bezierFixedXMseObj_witness_eq (z : EuclideanSpace ℝ (Fin 3))
    (hz0 : z 0 = 0) (hz2 : z 2 = 1) :
    bezierFixedXMseObj witnessSample 2 witnessParams z =
      1 / 27 + (1 / 3) * (5 / 12 - z 1 / 2) ^ 2 := by
  rw [bezierFixedXMseObj_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, bernsteinDesignOp_apply,
    empiricalCdfVec_witnessSample]
  have hB0 : bezierCoord 2 z (witnessParams 0) = 0 := by
    change bezierCoord 2 z 0 = 0; rw [bezierCoord_zero, hz0]
  have hB1 : bezierCoord 2 z (witnessParams 1) = (1 + 2 * z 1) / 4 := by
    change bezierCoord 2 z (1 / 2) = (1 + 2 * z 1) / 4
    rw [bezierCoord_apply, Fin.sum_univ_three]
    simp only [bernsteinPolynomial, Fin.val_zero, Fin.val_one, Fin.val_two, eval_mul, eval_natCast,
      eval_pow, eval_sub, eval_one, eval_X]
    change _ * z 0 + _ * z 1 + _ * z 2 = _; rw [hz0, hz2]; norm_num [Nat.choose]; ring
  have hB2 : bezierCoord 2 z (witnessParams 2) = 1 := by
    change bezierCoord 2 z 1 = 1; rw [bezierCoord_one]; exact hz2
  rw [hB0, hB1, hB2]; norm_num; ring

private lemma bezierFixedXMseGrad_witnessInitZ_apply :
    bezierFixedXMseGrad witnessSample 2 witnessParams witnessInitZ =
      WithLp.toLp 2 ![(-7 / 24 : ℝ), -5 / 36, -5 / 72] := by
  ext i; rw [bezierFixedXMseGrad_apply, Fin.sum_univ_three]
  have he (j : Fin 3) : empiricalCdfOfFintype witnessSample (witnessSample j) =
      ((j : ℕ) + 1 : ℝ) / 3 := empiricalCdfVec_witnessSample j
  have hz0 : bezierCoord 2 witnessInitZ (witnessParams 0) = 0 := by
    change bezierCoord 2 witnessInitZ 0 = 0; rw [bezierCoord_zero]; rfl
  have hz1 : bezierCoord 2 witnessInitZ (witnessParams 1) = 1 / 4 := by
    change bezierCoord 2 witnessInitZ (1 / 2) = 1 / 4
    rw [bezierCoord_apply, Fin.sum_univ_three]
    simp only [witnessInitZ, WithLp.ofLp_toLp, bernsteinPolynomial, Fin.val_zero, Fin.val_one,
      Fin.val_two, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    norm_num [Nat.choose]
  have hz2 : bezierCoord 2 witnessInitZ (witnessParams 2) = 1 := by
    change bezierCoord 2 witnessInitZ 1 = 1; rw [bezierCoord_one]; rfl
  rw [he 0, he 1, he 2, hz0, hz1, hz2]
  fin_cases i <;>
    simp [bernsteinDesignMatrix_apply, witnessParams, bernsteinPolynomial, Nat.choose] <;>
    norm_num

private lemma witness_opNorm_sq_le (v : EuclideanSpace ℝ (Fin 3)) :
    ‖bernsteinDesignOp 2 witnessParams v‖ ^ 2 ≤ (11 / 8 : ℝ) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : ‖bernsteinDesignOp 2 witnessParams v 0‖ ^ 2 = v 0 ^ 2 := by
    rw [bernsteinDesignOp_apply, Real.norm_eq_abs, sq_abs]
    change bezierCoord 2 v 0 ^ 2 = v 0 ^ 2; rw [bezierCoord_zero]
  have h2 : ‖bernsteinDesignOp 2 witnessParams v 2‖ ^ 2 = v 2 ^ 2 := by
    rw [bernsteinDesignOp_apply, Real.norm_eq_abs, sq_abs]
    change bezierCoord 2 v 1 ^ 2 = v 2 ^ 2; rw [bezierCoord_one]; rfl
  have h1 : ‖bernsteinDesignOp 2 witnessParams v 1‖ ^ 2 = (v 0 / 4 + v 1 / 2 + v 2 / 4) ^ 2 := by
    rw [bernsteinDesignOp_apply, Real.norm_eq_abs, sq_abs]
    change bezierCoord 2 v (1 / 2) ^ 2 = _; rw [bezierCoord_apply, Fin.sum_univ_three]
    simp only [bernsteinPolynomial, Fin.val_zero, Fin.val_one, Fin.val_two, eval_mul,
      eval_natCast, eval_pow, eval_sub, eval_one, eval_X]; norm_num [Nat.choose]; ring
  have hcs : (v 0 / 4 + v 1 / 2 + v 2 / 4) ^ 2 ≤ (3 / 8 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    have hnn : 0 ≤ (1 / 16 : ℝ) *
        ((2 * v 0 - v 1) ^ 2 + (v 1 - 2 * v 2) ^ 2 + (v 0 - v 2) ^ 2) := by positivity
    linarith
  simp only [Real.norm_eq_abs, sq_abs] at h0 h1 h2 ⊢
  rw [h0, h1, h2]; nlinarith [sq_nonneg (v 1)]

/-- Concrete degree-2 intended-domain non-vacuity witness verifying joint feasibility of fixed-$x$
parametrization, global optimality of `witnessOptZ`, non-zero initial gradient, explicit bounds
`2/3 ≤ β ≤ 11/12`, strict one-step PGD descent at `η = 1/β`, and the `O(1/N)` convergence bound
for all `N ≥ 1`. -/
theorem bezierFixedXMse_fin2_witness :
    let β := bezierFixedXMseSmoothConst 2 witnessParams
    let η := 1 / β
    (1 ≤ (2 : ℕ)) ∧ witnessCtrlX ∈ monotoneEndpointSet 2 0 1 ∧
    (witnessCtrlX, witnessInitZ) ∈ bezierMonotoneSet 2 0 1 ∧
    (witnessCtrlX, witnessInitZ) ∈ bezierValidSet 2 0 1 ∧
    (∀ j : Fin 3, witnessParams j = bezierParamInv 2 witnessCtrlX (witnessSample j) ∧
      witnessParams j ∈ Set.Icc (0 : ℝ) 1 ∧
      bezierCoord 2 witnessCtrlX (witnessParams j) = witnessSample j) ∧
    witnessInitZ ∈ bezierMonotoneZ 2 ∧ witnessOptZ ∈ bezierMonotoneZ 2 ∧
    IsMinOn (bezierFixedXMseObj witnessSample 2 witnessParams) (bezierMonotoneZ 2) witnessOptZ ∧
    bezierFixedXMseObj witnessSample 2 witnessParams witnessOptZ = 1 / 27 ∧
    bezierFixedXMseObj witnessSample 2 witnessParams witnessInitZ = 41 / 432 ∧
    bezierFixedXMseGrad witnessSample 2 witnessParams witnessInitZ ≠ 0 ∧
    (2 / 3 : ℝ) ≤ β ∧ β ≤ 11 / 12 ∧ 0 < β ∧
    bezierPgdIter witnessSample 2 witnessParams η witnessInitZ 1 ∈ bezierMonotoneZ 2 ∧
    bezierFixedXMseObj witnessSample 2 witnessParams
        (bezierPgdIter witnessSample 2 witnessParams η witnessInitZ 1) <
      bezierFixedXMseObj witnessSample 2 witnessParams witnessInitZ ∧
    (∀ N : ℕ, 1 ≤ N →
      bezierFixedXMseObj witnessSample 2 witnessParams
          (bezierPgdIter witnessSample 2 witnessParams η witnessInitZ N) - 1 / 27 ≤
        β * (25 / 36) / (2 * (N : ℝ))) := by
  intro β η
  have hx_mem : witnessCtrlX ∈ monotoneEndpointSet 2 0 1 := by
    rw [mem_monotoneEndpointSet_iff]; refine ⟨rfl, rfl, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [witnessCtrlX]
  have hz0_mem : witnessInitZ ∈ bezierMonotoneZ 2 := by
    rw [mem_bezierMonotoneZ_iff]; refine ⟨rfl, rfl, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [witnessInitZ]
  have hzOpt_mem : witnessOptZ ∈ bezierMonotoneZ 2 := by
    rw [mem_bezierMonotoneZ_iff]; refine ⟨rfl, rfl, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [witnessOptZ]
  have hxz_mono : (witnessCtrlX, witnessInitZ) ∈ bezierMonotoneSet 2 0 1 :=
    mem_bezierMonotoneSet_iff.mpr ⟨hx_mem, hz0_mem⟩
  have hxz_valid : (witnessCtrlX, witnessInitZ) ∈ bezierValidSet 2 0 1 :=
    bezierMonotoneSet_subset_bezierValidSet (by norm_num) hxz_mono
  have ht_param : ∀ j : Fin 3,
      witnessParams j = bezierParamInv 2 witnessCtrlX (witnessSample j) ∧
      witnessParams j ∈ Set.Icc (0 : ℝ) 1 ∧
      bezierCoord 2 witnessCtrlX (witnessParams j) = witnessSample j := fun j ↦ by
    have hmem : witnessParams j ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases j <;> norm_num [witnessParams]
    have hcoord : bezierCoord 2 witnessCtrlX (witnessParams j) = witnessSample j := by
      rw [bezierCoord_witnessCtrlX]; fin_cases j <;> rfl
    have hinv : bezierParamInv 2 witnessCtrlX (witnessSample j) = witnessParams j := by
      conv_lhs => rw [← hcoord]
      exact bezierParamInv_bezierCoord hxz_valid hmem
    exact ⟨hinv.symm, hmem, hcoord⟩
  have hopt_val : bezierFixedXMseObj witnessSample 2 witnessParams witnessOptZ = 1 / 27 := by
    rw [bezierFixedXMseObj_witness_eq witnessOptZ rfl rfl]
    change 1 / 27 + (1 / 3) * (5 / 12 - (5 / 6 : ℝ) / 2) ^ 2 = 1 / 27; norm_num
  have hinit_val : bezierFixedXMseObj witnessSample 2 witnessParams witnessInitZ = 41 / 432 := by
    rw [bezierFixedXMseObj_witness_eq witnessInitZ rfl rfl]
    change 1 / 27 + (1 / 3) * (5 / 12 - (0 : ℝ) / 2) ^ 2 = 41 / 432; norm_num
  have hmin : IsMinOn (bezierFixedXMseObj witnessSample 2 witnessParams)
      (bezierMonotoneZ 2) witnessOptZ := fun z hz ↦ by
    rw [mem_bezierMonotoneZ_iff] at hz
    change bezierFixedXMseObj witnessSample 2 witnessParams witnessOptZ ≤
      bezierFixedXMseObj witnessSample 2 witnessParams z
    rw [hopt_val, bezierFixedXMseObj_witness_eq z hz.1 hz.2.1]
    linarith [sq_nonneg (5 / 12 - z 1 / 2)]
  have hgrad_ne : bezierFixedXMseGrad witnessSample 2 witnessParams witnessInitZ ≠ 0 := fun h ↦ by
    have h1 : bezierFixedXMseGrad witnessSample 2 witnessParams witnessInitZ 1 = 0 := by rw [h]; rfl
    rw [bezierFixedXMseGrad_witnessInitZ_apply] at h1
    change (-5 / 36 : ℝ) = 0 at h1; norm_num at h1
  have hβ_low : (2 / 3 : ℝ) ≤ β := by
    have h := two_div_add_one_le_bezierFixedXMseSmoothConst 2 witnessParams; norm_num at h; exact h
  have hβ_upp : β ≤ 11 / 12 := by
    have hB_norm : ‖bernsteinDesignOp 2 witnessParams‖ ≤ Real.sqrt (11 / 8) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)), mul_pow, Real.sq_sqrt (by norm_num)]
      exact Real.sqrt_le_sqrt (witness_opNorm_sq_le v)
    have hB_sq_norm : ‖bernsteinDesignOp 2 witnessParams‖ ^ 2 ≤ 11 / 8 :=
      (pow_le_pow_left₀ (norm_nonneg _) hB_norm 2).trans_eq (Real.sq_sqrt (by norm_num))
    change bezierFixedXMseSmoothConst 2 witnessParams ≤ 11 / 12
    rw [bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_sq]
    norm_num at hB_sq_norm ⊢; linarith
  have hβ_pos : 0 < β := by linarith
  have hη_bounds : (12 / 11 : ℝ) ≤ η ∧ η ≤ 3 / 2 :=
    ⟨by change 12 / 11 ≤ 1 / β; rw [le_div_iff₀ hβ_pos]; linarith,
     by change 1 / β ≤ 3 / 2; rw [div_le_iff₀ hβ_pos]; linarith⟩
  have hz1_mem : bezierPgdIter witnessSample 2 witnessParams η witnessInitZ 1 ∈
      bezierMonotoneZ 2 :=
    bezierPgdIter_mem_bezierMonotoneZ (by decide) witnessSample witnessParams η hz0_mem 1
  have hz1_eq : bezierPgdIter witnessSample 2 witnessParams η witnessInitZ 1 =
      WithLp.toLp 2 ![(0 : ℝ), 5 * η / 36, 1] := by
    rw [bezierPgdIter_succ, bezierPgdIter_zero, bezierPgdStep_eq_extendEndpoints (by decide),
      bezierFixedXMseGrad_witnessInitZ_apply]
    set a := interiorCoords (witnessInitZ - η • WithLp.toLp 2 ![(-7 / 24 : ℝ), -5 / 36, -5 / 72])
    have ha0 : a 0 = 5 * η / 36 := by simp [a, witnessInitZ]; ring
    have ha_mem : a ∈ isotonicBoxSet 1 0 1 := by
      rw [mem_isotonicBoxSet_iff]; refine ⟨fun i j _ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; fin_cases j; exact le_rfl
      · fin_cases i; dsimp; rw [ha0]; exact ⟨by linarith [hη_bounds.1], by linarith [hη_bounds.2]⟩
    rw [metricProj_eq_self ha_mem]; ext i; fin_cases i
    · simp [extendEndpoints_zero]
    · have h1 : (1 : Fin 3) = ⟨(0 : Fin 1).val + 1, by omega⟩ := rfl
      dsimp; rw [h1, extendEndpoints_interior, ha0]
    · change extendEndpoints 0 1 a (Fin.last 2) = _; rw [extendEndpoints_last (by decide)]; rfl
  have hdesc : bezierFixedXMseObj witnessSample 2 witnessParams
      (bezierPgdIter witnessSample 2 witnessParams η witnessInitZ 1) <
      bezierFixedXMseObj witnessSample 2 witnessParams witnessInitZ := by
    rw [hz1_eq, hinit_val, bezierFixedXMseObj_witness_eq _ rfl rfl]
    change 1 / 27 + (1 / 3) * (5 / 12 - (5 * η / 36) / 2) ^ 2 < 41 / 432
    have hsq_lt : (5 / 12 - (5 * η / 36) / 2) ^ 2 < (5 / 12 : ℝ) ^ 2 := by
      have hpos_m : 0 < 5 * η / 72 := by linarith [hη_bounds.1]
      have hlt_m : 5 * η / 72 < 5 / 12 := by linarith [hη_bounds.2]
      nlinarith
    linarith
  have hnorm_diff : ‖witnessInitZ - witnessOptZ‖ ^ 2 = 25 / 36 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [witnessInitZ, witnessOptZ]; norm_num
  have hrate : ∀ N : ℕ, 1 ≤ N →
      bezierFixedXMseObj witnessSample 2 witnessParams
          (bezierPgdIter witnessSample 2 witnessParams η witnessInitZ N) - 1 / 27 ≤
        β * (25 / 36) / (2 * (N : ℝ)) := fun N hN ↦ by
    have h := bezierFixedXMseObj_bezierPgdIter_sub_le (by decide : 1 ≤ 2)
      witnessSample witnessParams witnessInitZ hzOpt_mem hN
    rwa [hopt_val, hnorm_diff] at h
  exact ⟨by decide, hx_mem, hxz_mono, hxz_valid, ht_param, hz0_mem, hzOpt_mem, hmin,
    hopt_val, hinit_val, hgrad_ne, hβ_low, hβ_upp, hβ_pos, hz1_mem, hdesc, hrate⟩

end Witness

end Papers.arxiv_2606_23841
