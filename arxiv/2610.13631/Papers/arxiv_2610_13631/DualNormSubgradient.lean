module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Papers.arxiv_2610_13631.ProblemSetup

/-!
# Borel-Measurable Dual-Norm Subgradient Selector

Constructs the canonical Borel-measurable subgradient `subgradDualNormPenalty e M_g` of the
dual-norm constraint penalty `dualNormPenalty e` on `Matrix (Fin K) (Fin P) ℝ` via
minimum-Euclidean-norm tie-breaking over compact convex argmax fibers (`dualMaxCoordSelector`)
and proves its measurability (`measurable_subgradDualNormPenalty`, `measurable_dualNormPenalty`),
pairing identity (`inner_subgradDualNormPenalty_self`), exact subgradient inequality
(`subgradDualNormPenalty_ineq`), and norm-equivalence growth bounds
(`norm_subgradDualNormPenalty_le`, `dualNormPenalty_le`).

## Main declarations

- `Papers.arxiv_2610_13631.dualNormEquivConst`,
  `Papers.arxiv_2610_13631.dualNormEquivConst_nonneg`.
- `Papers.arxiv_2610_13631.measurable_dualNormPenalty`,
  `Papers.arxiv_2610_13631.subgradDualNormPenalty`,
  `Papers.arxiv_2610_13631.measurable_subgradDualNormPenalty`,
  `Papers.arxiv_2610_13631.inner_subgradDualNormPenalty_self`,
  `Papers.arxiv_2610_13631.subgradDualNormPenalty_ineq`,
  `Papers.arxiv_2610_13631.norm_subgradDualNormPenalty_le`,
  `Papers.arxiv_2610_13631.dualNormPenalty_le`.

## Source correspondence

- `main.tex`, Section 4 (lines 315–383), Section 5 (Theorem 2, lines 484–511), and
  Appendix A.6 (lines 2084–2601).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_13631

section DualNormSubgradient

/-- Norm-equivalence constant `√2 * ‖WithLp.toLp 2 ∘ e‖_{op}` relating the dual norm induced by
`e : E ≃ₗ[ℝ] (Fin P → ℝ)` to the Frobenius norm on `K × P` matrices. -/
noncomputable def dualNormEquivConst {P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) : ℝ :=
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
    (WithLp.linearEquiv 2 ℝ (Fin P → ℝ)).symm.toLinearMap.comp e.toLinearMap
  Real.sqrt 2 * ‖(⟨L, L.continuous_of_finiteDimensional⟩ : E →L[ℝ] EuclideanSpace ℝ (Fin P))‖

theorem dualNormEquivConst_nonneg {P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    0 ≤ dualNormEquivConst e :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private lemma norm_toLp_coord_le {P : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (v : E) :
    Real.sqrt 2 * ‖WithLp.toLp 2 (e v)‖ ≤ dualNormEquivConst e * ‖v‖ := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
    (WithLp.linearEquiv 2 ℝ (Fin P → ℝ)).symm.toLinearMap.comp e.toLinearMap
  let T : E →L[ℝ] EuclideanSpace ℝ (Fin P) := ⟨L, L.continuous_of_finiteDimensional⟩
  have hop : ‖WithLp.toLp 2 (e v)‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  rw [dualNormEquivConst, mul_assoc]
  exact mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)

private lemma inner_vecMulVec_oneHot_eq_coordDot {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (u : EuclideanSpace ℝ (Fin K)) (v : E) (M : Matrix (Fin K) (Fin P) ℝ) :
    ⟪Matrix.vecMulVec u.ofLp (e v), M⟫ =
      Optimization.coordDotFunctional e (Matrix.vecMul u M) v := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Optimization.coordDotFunctional_apply, dotProduct,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ≥0) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact continuous_const
  | @insert a s ha ih =>
      have hfun : (fun x ↦ (insert a s).sup (fun i ↦ f i x)) =
          fun x ↦ f a x ⊔ s.sup (fun i ↦ f i x) := funext fun _ ↦ Finset.sup_insert
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def coordDualLinearMap {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (p : Fin K × Fin K) : (Fin K → Fin P → ℝ) →ₗ[ℝ] StrongDual ℝ E where
  toFun M :=
    Optimization.coordDotFunctional e
      (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) (Matrix.of M))
  map_add' M₁ M₂ := by
    ext x
    simp only [Optimization.coordDotFunctional_apply, add_apply, Matrix.of_apply,
      Pi.add_apply, Matrix.vecMul, dotProduct, mul_add, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
  map_smul' c M := by
    ext x
    simp only [Optimization.coordDotFunctional_apply, smul_apply, smul_eq_mul, Matrix.of_apply,
      Pi.smul_apply, Matrix.vecMul, dotProduct, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Measurability of the dual-norm penalty `dualNormPenalty e` on `Matrix (Fin K) (Fin P) ℝ`. -/
lemma measurable_dualNormPenalty {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    Measurable (dualNormPenalty (K := K) e) := by
  have hcont_fn : Continuous fun M : Fin K → Fin P → ℝ ↦
      ((Finset.univ.sup fun p : Fin K × Fin K ↦ ‖coordDualLinearMap e p M‖₊ : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (continuous_finset_sup_nnreal Finset.univ
      (fun p M ↦ ‖coordDualLinearMap e p M‖₊)
      fun p _ ↦ (coordDualLinearMap e p).continuous_of_finiteDimensional.nnNorm)
  exact hcont_fn.measurable.comp (Matrix.ofMeasurableEquiv (Fin K) (Fin P) ℝ).symm.measurable

lemma measurable_from_top {Q β : Type*} [MeasurableSpace β] (f : Q → β) :
    @Measurable Q β ⊤ _ f := fun _ _ ↦ trivial

lemma measurable_eval_fintype {Ω Q β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Finite Q] (p : Ω → Q) (hp : @Measurable Ω Q _ ⊤ p)
    (F : Q → Ω → β) (hF : ∀ q : Q, Measurable (F q)) :
    Measurable fun ω ↦ F (p ω) ω := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let _ : MeasurableSpace Q := ⊤
  intro t ht
  have hpre : (fun ω ↦ F (p ω) ω) ⁻¹' t = ⋃ q : Q, ({ω : Ω | p ω = q} ∩ (F q) ⁻¹' t) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.inter (hp (t := {q}) trivial) (hF q ht)

lemma measurable_choose_argmax_finset {Ω Q : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Nonempty Q] (G : Ω → Q → ℝ) (hG : ∀ q : Q, Measurable fun ω ↦ G ω q) :
    @Measurable Ω Q _ ⊤ fun ω ↦
      Classical.choose (Finset.exists_max_image Finset.univ (G ω) Finset.univ_nonempty) := by
  classical
  let _ : MeasurableSpace Q := ⊤
  let f : Ω → Q := fun ω ↦
    Classical.choose (Finset.exists_max_image Finset.univ (G ω) Finset.univ_nonempty)
  let A : Finset Q → Set Ω := fun S ↦ {ω : Ω | ∀ q : Q, (∀ q' : Q, G ω q' ≤ G ω q) ↔ q ∈ S}
  have hA_meas : ∀ S : Finset Q, MeasurableSet (A S) := fun S ↦ by
    have hA_eq : A S = (⋂ q ∈ S, ⋂ q' : Q, {ω : Ω | G ω q' ≤ G ω q}) ∩
        (⋂ q ∈ Finset.univ \ S, ⋃ q' : Q, {ω : Ω | G ω q < G ω q'}) := by
      ext ω
      simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨fun q hq q' ↦ (h q).mpr hq q', fun q hq ↦ ?_⟩, fun ⟨h1, h2⟩ q ↦ ?_⟩
      · by_contra hle; push Not at hle; exact hq ((h q).mp hle)
      · refine ⟨fun hmax ↦ ?_, fun hq ↦ h1 q hq⟩
        by_contra hnot; obtain ⟨q', hlt⟩ := h2 q hnot; exact not_lt_of_ge (hmax q') hlt
    rw [hA_eq]
    exact MeasurableSet.inter
      (MeasurableSet.biInter (Finset.countable_toSet S) fun q _ ↦
        MeasurableSet.iInter fun q' ↦ measurableSet_le (hG q') (hG q))
      (MeasurableSet.biInter (Finset.countable_toSet _) fun q _ ↦
        MeasurableSet.iUnion fun q' ↦ measurableSet_lt (hG q) (hG q'))
  have hf_const : ∀ (S : Finset Q) (ω₁ ω₂ : Ω), ω₁ ∈ A S → ω₂ ∈ A S → f ω₁ = f ω₂ := by
    intro S ω₁ ω₂ h₁ h₂
    have hpred : (fun q : Q ↦ q ∈ Finset.univ ∧ ∀ q' ∈ Finset.univ, G ω₁ q' ≤ G ω₁ q) =
        (fun q : Q ↦ q ∈ Finset.univ ∧ ∀ q' ∈ Finset.univ, G ω₂ q' ≤ G ω₂ q) := by
      ext q; simp only [Finset.mem_univ, true_and, forall_true_left]; exact (h₁ q).trans (h₂ q).symm
    dsimp only [f]; congr 1
  intro s _
  have hs_eq : f ⁻¹' s =
      ⋃ (S : Finset Q), if hS : ∃ ω, ω ∈ A S then (if f hS.choose ∈ s then A S else ∅) else ∅ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨fun hω ↦ ⟨Finset.univ.filter fun q : Q ↦ ∀ q' : Q, G ω q' ≤ G ω q, ?_⟩,
      fun ⟨S, hS_mem⟩ ↦ ?_⟩
    · have hmem : ω ∈ A (Finset.univ.filter fun q : Q ↦ ∀ q' : Q, G ω q' ≤ G ω q) := fun q ↦ by simp
      split_ifs with hex hchoose
      · exact hmem
      · exact False.elim (hchoose (by rwa [hf_const _ hex.choose ω hex.choose_spec hmem]))
      · exact False.elim (hex ⟨ω, hmem⟩)
    · rcases em (∃ ω, ω ∈ A S) with hex | hex <;>
        simp only [hex, ↓reduceDIte, Set.mem_empty_iff_false, Set.mem_ite_empty_right] at hS_mem
      obtain ⟨hchoose, hmem⟩ := hS_mem
      rwa [hf_const S ω hex.choose hmem hex.choose_spec]
  rw [hs_eq]
  refine MeasurableSet.iUnion fun S ↦ ?_
  split_ifs <;> [exact hA_meas S; exact MeasurableSet.empty; exact MeasurableSet.empty]

private lemma dualFunctionalMaximizer_spec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ψ : StrongDual ℝ E) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ ψ v = ‖ψ‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨v, hv_mem, hv_max⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) ψ.continuous.continuousOn
  have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_mem
  have h0 : 0 ≤ ψ v := by simpa using hv_max (Metric.mem_closedBall_self zero_le_one)
  refine ⟨v, hv_norm, le_antisymm
    ((le_abs_self _).trans ((ψ.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv_norm)))
    (ContinuousLinearMap.opNorm_le_bound ψ h0 fun x ↦ ?_)⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := ‖x‖⁻¹ • x
    have hunorm : ‖u‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    have hmax_neg : ψ (-u) ≤ ψ v :=
      hv_max (by rw [mem_closedBall_zero_iff, norm_neg]; exact hunorm)
    simp only [map_neg] at hmax_neg
    have hu_abs : |ψ u| ≤ ψ v :=
      abs_le.mpr ⟨neg_le.mp hmax_neg, hv_max (mem_closedBall_zero_iff.mpr hunorm)⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hxpos] at hu_abs
    rw [Real.norm_eq_abs, ← div_le_iff₀ hxpos, div_eq_inv_mul]; exact hu_abs

private lemma strictMidpoint_sum_sq {P : ℕ} {x y : Fin P → ℝ} (hxy : x ≠ y) :
    (∑ j : Fin P, (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) j) ^ 2) <
      (1 / 2 : ℝ) * (∑ j : Fin P, (x j) ^ 2) + (1 / 2 : ℝ) * (∑ j : Fin P, (y j) ^ 2) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin P, x j₀ ≠ y j₀ := by
    by_contra h; push Not at h; exact hxy (funext h)
  have hle : ∀ j ∈ Finset.univ, (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) j) ^ 2 ≤
      (1 / 2 : ℝ) * (x j) ^ 2 + (1 / 2 : ℝ) * (y j) ^ 2 := fun j _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [sq_nonneg (x j - y j)]
  have hlt : (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) j₀) ^ 2 <
      (1 / 2 : ℝ) * (x j₀) ^ 2 + (1 / 2 : ℝ) * (y j₀) ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)]
  simpa [Finset.mul_sum, Finset.sum_add_distrib] using
    Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hlt⟩

private lemma isCompact_unitPreimage_coord {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) : IsCompact {x : Fin P → ℝ | ‖e.symm x‖ ≤ 1} := by
  let eCLM : E →L[ℝ] (Fin P → ℝ) := ⟨e.toLinearMap, e.toLinearMap.continuous_of_finiteDimensional⟩
  obtain ⟨C, hC0, hC⟩ := eCLM.bound
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_le e.symm.toLinearMap.continuous_of_finiteDimensional.norm continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Fin P → ℝ)) (r := C)).subset fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖x‖ = ‖eCLM (e.symm x)‖ := by simp [eCLM]
        _ ≤ C * ‖e.symm x‖ := hC (e.symm x)
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hx hC0.le
        _ = C := mul_one C)

private lemma isCompact_dualMaxFiber {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (ψ : StrongDual ℝ E) :
    IsCompact {x : Fin P → ℝ | ‖e.symm x‖ ≤ 1 ∧ ψ (e.symm x) = ‖ψ‖} :=
  (isCompact_unitPreimage_coord e).of_isClosed_subset
    ((isClosed_le e.symm.toLinearMap.continuous_of_finiteDimensional.norm continuous_const).inter
      (isClosed_eq (ψ.continuous.comp e.symm.toLinearMap.continuous_of_finiteDimensional)
        continuous_const))
    fun _ hx ↦ hx.1

private lemma nonempty_dualMaxFiber {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (ψ : StrongDual ℝ E) :
    {x : Fin P → ℝ | ‖e.symm x‖ ≤ 1 ∧ ψ (e.symm x) = ‖ψ‖}.Nonempty := by
  obtain ⟨v, hv1, hv_apply⟩ := dualFunctionalMaximizer_spec ψ
  exact ⟨e v, by simpa using ⟨hv1, hv_apply⟩⟩

private noncomputable def dualMaxCoordSelector {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (ψ : StrongDual ℝ E) : Fin P → ℝ :=
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  Classical.choose ((isCompact_dualMaxFiber e ψ).exists_isMinOn (nonempty_dualMaxFiber e ψ)
    (by fun_prop : Continuous fun x : Fin P → ℝ ↦ ∑ j : Fin P, (x j) ^ 2).continuousOn)

private lemma dualMaxCoordSelector_spec {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (ψ : StrongDual ℝ E) :
    ‖e.symm (dualMaxCoordSelector e ψ)‖ ≤ 1 ∧ ψ (e.symm (dualMaxCoordSelector e ψ)) = ‖ψ‖ ∧
      ∀ y : Fin P → ℝ, ‖e.symm y‖ ≤ 1 → ψ (e.symm y) = ‖ψ‖ →
        (∑ j : Fin P, (dualMaxCoordSelector e ψ j) ^ 2) ≤ ∑ j : Fin P, (y j) ^ 2 := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have h := Classical.choose_spec
    ((isCompact_dualMaxFiber e ψ).exists_isMinOn (nonempty_dualMaxFiber e ψ)
      (by fun_prop : Continuous fun x : Fin P → ℝ ↦ ∑ j : Fin P, (x j) ^ 2).continuousOn)
  exact ⟨h.1.1, h.1.2, fun y hy1 hy2 ↦ h.2 ⟨hy1, hy2⟩⟩

private lemma dualMaxCoordSelector_unique {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (ψ : StrongDual ℝ E) (y : Fin P → ℝ) (hy1 : ‖e.symm y‖ ≤ 1) (hy2 : ψ (e.symm y) = ‖ψ‖)
    (hmin : (∑ j : Fin P, (y j) ^ 2) ≤ ∑ j : Fin P, (dualMaxCoordSelector e ψ j) ^ 2) :
    y = dualMaxCoordSelector e ψ := by
  by_contra hne
  obtain ⟨hx1, hx2, hx_min⟩ := dualMaxCoordSelector_spec e ψ
  let m : Fin P → ℝ := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • dualMaxCoordSelector e ψ
  have hsmul :
      e.symm m = (1 / 2 : ℝ) • e.symm y + (1 / 2 : ℝ) • e.symm (dualMaxCoordSelector e ψ) := by
    simp [m]
  have hm1 : ‖e.symm m‖ ≤ 1 := by
    rw [hsmul]
    calc ‖(1 / 2 : ℝ) • e.symm y + (1 / 2 : ℝ) • e.symm (dualMaxCoordSelector e ψ)‖
        ≤ ‖(1 / 2 : ℝ) • e.symm y‖ + ‖(1 / 2 : ℝ) • e.symm (dualMaxCoordSelector e ψ)‖ :=
          norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖e.symm y‖ + (1 / 2 : ℝ) * ‖e.symm (dualMaxCoordSelector e ψ)‖ := by
          simp [norm_smul]
      _ ≤ 1 := by linarith
  have hm2 : ψ (e.symm m) = ‖ψ‖ := by
    rw [hsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy2, hx2]; ring
  linarith [strictMidpoint_sum_sq hne, hx_min m hm1 hm2]

private lemma measurable_dualMaxCoordSelector {P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    Measurable (dualMaxCoordSelector e) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let B : Set (Fin P → ℝ) := {x : Fin P → ℝ | ‖e.symm x‖ ≤ 1}
  have hB_compact : IsCompact B := isCompact_unitPreimage_coord e
  have hB_compSpace : CompactSpace B := isCompact_iff_compactSpace.mp hB_compact
  let Q : (Fin P → ℝ) → ℝ := fun x ↦ ∑ j : Fin P, (x j) ^ 2
  have hQ_cont : Continuous Q := by fun_prop
  let Φ : Set (Fin P → ℝ) → Set (StrongDual ℝ E) := fun S ↦
    {ψ : StrongDual ℝ E | ∃ x ∈ B, x ∈ S ∧ ψ (e.symm x) = ‖ψ‖}
  have hΦ_closed : ∀ S : Set (Fin P → ℝ), IsClosed S → IsClosed (Φ S) := fun S hSc ↦ by
    let F : Set (StrongDual ℝ E × B) := {p | p.2.1 ∈ S ∧ p.1 (e.symm p.2.1) = ‖p.1‖}
    have hF_closed : IsClosed F :=
      (hSc.preimage (continuous_subtype_val.comp continuous_snd)).inter (isClosed_eq
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.comp₂ continuous_fst
          (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
            (continuous_subtype_val.comp continuous_snd)))
        continuous_fst.norm)
    have himg : Φ S = Prod.fst '' F := by
      ext ψ
      exact ⟨fun ⟨x, hxB, hxS, hψ⟩ ↦ ⟨⟨ψ, ⟨x, hxB⟩⟩, ⟨hxS, hψ⟩, rfl⟩,
        fun ⟨⟨_, ⟨x, hxB⟩⟩, ⟨hxS, hψ⟩, rfl⟩ ↦ ⟨x, hxB, hxS, hψ⟩⟩
    rw [himg]; exact isClosedMap_fst_of_compactSpace F hF_closed
  let m : StrongDual ℝ E → ℝ := fun ψ ↦ Q (dualMaxCoordSelector e ψ)
  have hm_meas : Measurable m := by
    refine measurable_of_Iic fun r ↦ ?_
    have hpre : m ⁻¹' Set.Iic r = Φ {x : Fin P → ℝ | Q x ≤ r} := by
      ext ψ; simp only [Set.mem_preimage, Set.mem_Iic, m, Φ, Set.mem_ofPred_eq]
      obtain ⟨hx1, hx2, hx_min⟩ := dualMaxCoordSelector_spec e ψ
      exact ⟨fun h ↦ ⟨dualMaxCoordSelector e ψ, hx1, h, hx2⟩,
        fun ⟨x, hxB, hQx, hψx⟩ ↦ (hx_min x hxB hψx).trans hQx⟩
    rw [hpre]; exact (hΦ_closed _ (isClosed_le hQ_cont continuous_const)).measurableSet
  refine Measurable.of_eval fun j ↦ measurable_of_Iic fun r ↦ ?_
  have hpre_j : (fun ψ ↦ dualMaxCoordSelector e ψ j) ⁻¹' Set.Iic r =
      ⋂ q : ℚ, ({ψ : StrongDual ℝ E | m ψ < (q : ℝ)}ᶜ ∪
        Φ {x : Fin P → ℝ | Q x ≤ (q : ℝ) ∧ x j ≤ r}) := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq, Φ, not_lt]
    obtain ⟨hx1, hx2, _⟩ := dualMaxCoordSelector_spec e ψ
    refine ⟨fun hj q ↦ ?_, fun hq ↦ ?_⟩
    · by_cases hmq : (q : ℝ) ≤ m ψ
      · exact Or.inl hmq
      · exact Or.inr ⟨dualMaxCoordSelector e ψ, hx1, ⟨(not_le.mp hmq).le, hj⟩, hx2⟩
    · have hseq : ∀ k : ℕ, ∃ x : Fin P → ℝ,
          x ∈ B ∧ Q x ≤ m ψ + 1 / ((k : ℝ) + 1) ∧ x j ≤ r ∧ ψ (e.symm x) = ‖ψ‖ := fun k ↦ by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (m ψ)
          (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
        rcases hq q with hle | ⟨x, hxB, ⟨hQx, hxj⟩, hψx⟩
        · exact absurd hq1 (not_lt_of_ge hle)
        · exact ⟨x, hxB, hQx.trans hq2.le, hxj, hψx⟩
      choose x_seq hxB_seq hQ_seq hxj_seq hψ_seq using hseq
      obtain ⟨x, hxB, φ, hφ_mono, hφ_tend⟩ := hB_compact.tendsto_subseq hxB_seq
      have hQ_lim : Q x ≤ m ψ := by
        have h1 : Tendsto (fun k ↦ Q (x_seq (φ k))) atTop (𝓝 (Q x)) :=
          hQ_cont.continuousAt.tendsto.comp hφ_tend
        have h2 : Tendsto (fun k ↦ m ψ + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (m ψ)) := by
          have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp
              hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add hinv
        exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ hQ_seq (φ k))
      have hψ_lim : ψ (e.symm x) = ‖ψ‖ := by
        have hconst : Tendsto (fun k ↦ ψ (e.symm (x_seq (φ k)))) atTop (𝓝 ‖ψ‖) := by
          have heq : (fun k ↦ ψ (e.symm (x_seq (φ k)))) = fun _ ↦ ‖ψ‖ :=
            funext fun k ↦ hψ_seq (φ k)
          rw [heq]; exact tendsto_const_nhds
        exact tendsto_nhds_unique ((ψ.continuous.comp
          e.symm.toLinearMap.continuous_of_finiteDimensional).continuousAt.tendsto.comp hφ_tend)
          hconst
      have hxj_lim : x j ≤ r := le_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp
        hφ_tend) (Eventually.of_forall fun k ↦ hxj_seq (φ k))
      rwa [← dualMaxCoordSelector_unique e ψ x hxB hψ_lim hQ_lim]
  rw [hpre_j]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.union
    (measurableSet_lt hm_meas measurable_const).compl
    (hΦ_closed _ ((isClosed_le hQ_cont continuous_const).inter
      (isClosed_le (continuous_apply j) continuous_const))).measurableSet

section NeZeroK

variable {K P : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dualNormPenalty_eq_sup' (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) :
    dualNormPenalty e M_g =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin K × Fin K ↦
        ‖Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖) := by
  let F : Fin K × Fin K → ℝ := fun p ↦
    ‖Optimization.coordDotFunctional e
      (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty F fun p _ ↦
    (dualNormPenalty_le_iff e M_g).mp le_rfl p.1 p.2)
  rw [dualNormPenalty_le_iff]
  exact fun i j ↦ Finset.le_sup' F (Finset.mem_univ (i, j))

private noncomputable def dualNormMaxPair (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) : Fin K × Fin K :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun p : Fin K × Fin K ↦
      ‖Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖)
    Finset.univ_nonempty)

private lemma measurable_dualNormMaxPair (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    @Measurable (Matrix (Fin K) (Fin P) ℝ) (Fin K × Fin K) _ ⊤ (dualNormMaxPair e) :=
  measurable_choose_argmax_finset _ fun p ↦
    (coordDualLinearMap e p).continuous_of_finiteDimensional.norm.measurable.comp
      (Matrix.ofMeasurableEquiv (Fin K) (Fin P) ℝ).symm.measurable

/-- Canonical Borel-measurable subgradient `∂φ(M_g)` of `dualNormPenalty e` at `M_g`, choosing the
minimum-Euclidean-norm dual maximizer on the active label pair. -/
noncomputable def subgradDualNormPenalty (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  let p := dualNormMaxPair e M_g
  let ψ := Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)
  Matrix.vecMulVec (oneHotLabel p.1 - oneHotLabel p.2).ofLp (dualMaxCoordSelector e ψ)

/-- Borel measurability of `subgradDualNormPenalty`. -/
theorem measurable_subgradDualNormPenalty (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    Measurable (subgradDualNormPenalty (K := K) e) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have heval : (fun M_g : Matrix (Fin K) (Fin P) ℝ ↦ subgradDualNormPenalty e M_g i j) =
      fun M_g ↦
        ((oneHotLabel (dualNormMaxPair e M_g).1).ofLp i -
          (oneHotLabel (dualNormMaxPair e M_g).2).ofLp i) *
          dualMaxCoordSelector e
            (coordDualLinearMap e (dualNormMaxPair e M_g)
              ((Matrix.ofMeasurableEquiv (Fin K) (Fin P) ℝ).symm M_g)) j := by
    ext M_g
    rfl
  rw [heval]
  refine Measurable.mul
    ((measurable_from_top fun p : Fin K × Fin K ↦
      ((oneHotLabel p.1).ofLp i - (oneHotLabel p.2).ofLp i : ℝ)).comp
      (measurable_dualNormMaxPair e)) ?_
  exact measurable_eval_fintype (dualNormMaxPair e) (measurable_dualNormMaxPair e)
    (fun p M_g ↦ dualMaxCoordSelector e
      (coordDualLinearMap e p ((Matrix.ofMeasurableEquiv (Fin K) (Fin P) ℝ).symm M_g)) j)
    fun p ↦ (continuous_apply j).measurable.comp ((measurable_dualMaxCoordSelector e).comp
      ((coordDualLinearMap e p).continuous_of_finiteDimensional.measurable.comp
        (Matrix.ofMeasurableEquiv (Fin K) (Fin P) ℝ).symm.measurable))

/-- Subgradient pairing identity `⟪subgradDualNormPenalty e M_g, M_g⟫ = dualNormPenalty e M_g`. -/
theorem inner_subgradDualNormPenalty_self (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) :
    ⟪subgradDualNormPenalty e M_g, M_g⟫ = dualNormPenalty e M_g := by
  let p := dualNormMaxPair e M_g
  let ψ := Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)
  let x := dualMaxCoordSelector e ψ
  have hv_apply := (dualMaxCoordSelector_spec e ψ).2.1
  have hp_max := (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun q : Fin K × Fin K ↦
      ‖Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel q.1 - oneHotLabel q.2) M_g)‖)
    Finset.univ_nonempty)).2
  have hp_eq : ‖ψ‖ = dualNormPenalty e M_g := by
    rw [dualNormPenalty_eq_sup']
    exact le_antisymm (Finset.le_sup' (fun q : Fin K × Fin K ↦
      ‖Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel q.1 - oneHotLabel q.2) M_g)‖) (Finset.mem_univ p))
      (Finset.sup'_le Finset.univ_nonempty _ fun q hq ↦ hp_max q hq)
  have heq : subgradDualNormPenalty e M_g =
      Matrix.vecMulVec (oneHotLabel p.1 - oneHotLabel p.2).ofLp (e (e.symm x)) := by
    simp [subgradDualNormPenalty, p, ψ, x]
  rw [heq, inner_vecMulVec_oneHot_eq_coordDot]
  exact hv_apply.trans hp_eq

/-- Exact subgradient inequality for `dualNormPenalty e`:
`⟪subgradDualNormPenalty e M_g, M_g' - M_g⟫ ≤ dualNormPenalty e M_g' - dualNormPenalty e M_g`. -/
theorem subgradDualNormPenalty_ineq (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g M_g' : Matrix (Fin K) (Fin P) ℝ) :
    ⟪subgradDualNormPenalty e M_g, M_g' - M_g⟫ ≤
      dualNormPenalty e M_g' - dualNormPenalty e M_g := by
  let p := dualNormMaxPair e M_g
  let ψ := Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)
  let v : E := e.symm (dualMaxCoordSelector e ψ)
  have hv1 : ‖v‖ ≤ 1 := (dualMaxCoordSelector_spec e ψ).1
  have hself := inner_subgradDualNormPenalty_self e M_g
  rw [inner_sub_right, hself]
  refine sub_le_sub_right ?_ _
  let ψ' := Optimization.coordDotFunctional e
    (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g')
  have heq : subgradDualNormPenalty e M_g =
      Matrix.vecMulVec (oneHotLabel p.1 - oneHotLabel p.2).ofLp (e v) := by
    dsimp [subgradDualNormPenalty, v, p, ψ]
    simp
  have h1 : ⟪subgradDualNormPenalty e M_g, M_g'⟫ = ψ' v := by
    rw [heq]; exact inner_vecMulVec_oneHot_eq_coordDot e _ v M_g'
  have h2 : ψ' v ≤ ‖ψ'‖ := by
    calc
      ψ' v ≤ |ψ' v| := le_abs_self _
      _ = ‖ψ' v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ψ'‖ * ‖v‖ := ψ'.le_opNorm v
      _ ≤ ‖ψ'‖ * 1 := mul_le_mul_of_nonneg_left hv1 (norm_nonneg _)
      _ = ‖ψ'‖ := mul_one _
  have h3 : ‖ψ'‖ ≤ dualNormPenalty e M_g' := by
    rw [dualNormPenalty_eq_sup']
    exact Finset.le_sup' (fun q : Fin K × Fin K ↦
      ‖Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel q.1 - oneHotLabel q.2) M_g')‖)
      (Finset.mem_univ p)
  exact h1 ▸ h2.trans h3

/-- Frobenius norm bound on `subgradDualNormPenalty e M_g`. -/
theorem norm_subgradDualNormPenalty_le (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) :
    ‖subgradDualNormPenalty e M_g‖ ≤ dualNormEquivConst e := by
  let p := dualNormMaxPair e M_g
  let ψ := Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)
  let v : E := e.symm (dualMaxCoordSelector e ψ)
  have hv1 : ‖v‖ ≤ 1 := (dualMaxCoordSelector_spec e ψ).1
  have heq : subgradDualNormPenalty e M_g =
      Matrix.vecMulVec (oneHotLabel p.1 - oneHotLabel p.2).ofLp
        (WithLp.toLp 2 (e v)).ofLp := by
    dsimp [subgradDualNormPenalty, v, p, ψ]
    simp
  rw [heq, norm_vecMulVec]
  have hu : ‖oneHotLabel p.1 - oneHotLabel p.2‖ ≤ Real.sqrt 2 :=
    norm_oneHotLabel_sub_le (oneHotLabel_mem_oneHotLabelSet p.1)
      (oneHotLabel_mem_oneHotLabelSet p.2)
  calc
    ‖oneHotLabel p.1 - oneHotLabel p.2‖ * ‖WithLp.toLp 2 (e v)‖
        ≤ Real.sqrt 2 * ‖WithLp.toLp 2 (e v)‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ ≤ dualNormEquivConst e * ‖v‖ := norm_toLp_coord_le e v
    _ ≤ dualNormEquivConst e * 1 :=
          mul_le_mul_of_nonneg_left hv1 (dualNormEquivConst_nonneg e)
    _ = dualNormEquivConst e := mul_one _

/-- Linear Frobenius growth bound `dualNormPenalty e M_g ≤ dualNormEquivConst e * ‖M_g‖`. -/
theorem dualNormPenalty_le (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (M_g : Matrix (Fin K) (Fin P) ℝ) :
    dualNormPenalty e M_g ≤ dualNormEquivConst e * ‖M_g‖ := by
  rw [← inner_subgradDualNormPenalty_self e M_g]
  calc
    ⟪subgradDualNormPenalty e M_g, M_g⟫
        ≤ |⟪subgradDualNormPenalty e M_g, M_g⟫| := le_abs_self _
    _ ≤ ‖subgradDualNormPenalty e M_g‖ * ‖M_g‖ := abs_real_inner_le_norm _ _
    _ ≤ dualNormEquivConst e * ‖M_g‖ :=
          mul_le_mul_of_nonneg_right (norm_subgradDualNormPenalty_le e M_g) (norm_nonneg _)

end NeZeroK

end DualNormSubgradient

end Papers.arxiv_2610_13631
