module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, Dick den Hertog,
   Ilker Birbil, "Linear Model Extraction via Factual and Counterfactual Queries",
   arXiv:2602.09748 (v1), https://arxiv.org/abs/2602.09748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2602_09748.CounterfactualOptimality

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Non-Differentiable Counterfactual Hyperplane Extraction and Algorithm 1

Formalization of Section 4.2.2 (Lemma 8, Algorithm 1, Theorem 9, and the 2D `ℓ_∞` example) of
Daan Otto, Jannis Kurtz, Dick den Hertog, and Ilker Birbil, *Linear Model Extraction via Factual
and Counterfactual Queries* (`arXiv:2602.09748v2`), verified under standard Lean axioms:

1. **Basis counterfactual independence**: proves Lemma 8
   (`cf_basis_linearIndependent_of_ne_zero`, `cf_basis_linearIndependent_of_eq_zero`).
2. **Gram–Schmidt completion and directional query strategies**: constructs `basisContaining`,
   models directional mechanisms (`IsDirectionalCFMechanism`, `exists_isDirectionalCFMechanism`),
   and formalizes adaptive decision-tree strategies (`CFQueryStrategy`,
   `solveHyperplaneFromBasisCF`).
3. **Algorithm 1 and query-complexity bounds (Theorem 9)**: proves that `algCFNondiffStrategy`
   recovers an equivalent hyperplane in `p + 1` queries when `qCF (e^0) ≠ e^0`
   (`cf_nondiff_extract_hyperplane`), and `algCFNondiffGeneralStrategy` recovers an equivalent
   hyperplane in at most `2 * p - 1` queries unconditionally
   (`cf_nondiff_extract_hyperplane_general`).
4. **Planar tie-breaking counterexample and 2D `ℓ_∞` example**: proves
   `counterexample_thm_CF_nondiff_tie_breaking` and `example_cf_2d_linf`.

## Main declarations

* `Papers.arxiv_2602_09748.cf_basis_linearIndependent_of_ne_zero`,
  `Papers.arxiv_2602_09748.cf_basis_linearIndependent_of_eq_zero`,
  `Papers.arxiv_2602_09748.IsDirectionalCFMechanism`,
  `Papers.arxiv_2602_09748.exists_isDirectionalCFMechanism`,
  `Papers.arxiv_2602_09748.basisContaining`, `Papers.arxiv_2602_09748.CFQueryStrategy`,
  `Papers.arxiv_2602_09748.solveHyperplaneFromBasisCF`,
  `Papers.arxiv_2602_09748.algCFNondiffStrategy`,
  `Papers.arxiv_2602_09748.cf_nondiff_extract_hyperplane`,
  `Papers.arxiv_2602_09748.algCFNondiffGeneralStrategy`,
  `Papers.arxiv_2602_09748.cf_nondiff_extract_hyperplane_general`,
  `Papers.arxiv_2602_09748.counterexample_thm_CF_nondiff_tie_breaking`,
  `Papers.arxiv_2602_09748.example_cf_2d_linf`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Section 4.2.2 (`preprint_version.tex:447-500`) and proofs (`preprint_version.tex:886-912`),
covering Lemma 8, Algorithm 1, Theorem 9, the `2p - 1` worst-case remark
(`preprint_version.tex:484`), and the
2D `ℓ_∞` example.

## Formalization Notes

1. In Theorem 9 (`\label{thm:CF_nondiff}`, `preprint_version.tex:481-483`), linear independence
   of the queried basis counterfactuals requires `qCF` to select counterfactuals along a
   consistent dual-norm maximizer as in Lemma 8 (`IsDirectionalCFMechanism`); under arbitrary
   tie-breaking on non-strictly convex norms such as `ℓ₁`, distinct basis inputs can map to one
   point (`counterexample_thm_CF_nondiff_tie_breaking`).
2. In the 2D `ℓ_∞` example (`preprint_version.tex:492`), solving `2 a₁ + a₂ = 1` and
   `a₁ - a₂ = 1` gives `(2 / 3, -1 / 3) = (1 / 3) • (2, -1)` rather than `(1 / 3) • (2, 1)`
   (`example_cf_2d_linf`).
-/

public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09748

variable {p : ℕ}

/-! ### 1. Linear Independence of Basis Counterfactuals (Lemma 8) -/

private lemma linearIndependent_add_smul_zero_of_ne_zero [NeZero p]
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (d : Fin p → ℝ)
    (h0 : V 0 + d 0 • V 0 ≠ 0) :
    LinearIndependent ℝ (fun i : Fin p ↦ V i + d i • V 0) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  let c : Fin p → ℝ := fun i ↦ g i + if i = 0 then ∑ k : Fin p, g k * d k else 0
  have hsum : ∑ i : Fin p, c i • V i = 0 := by
    have h1 : ∑ i : Fin p, c i • V i =
        (∑ i : Fin p, g i • V i) + ∑ i : Fin p, (if i = 0 then ∑ k, g k * d k else 0) • V i := by
      simp_rw [c, add_smul]; exact Finset.sum_add_distrib
    have h2 : ∑ i : Fin p, (if i = 0 then ∑ k, g k * d k else 0) • V i =
        ∑ i : Fin p, g i • (d i • V 0) := by
      rw [Fintype.sum_eq_single 0 (fun i hi ↦ by simp [hi])]
      simp only [↓reduceIte, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_smul (g i) (d i) (V 0)
    have h3 : (∑ i : Fin p, g i • V i) + ∑ i : Fin p, g i • (d i • V 0) =
        ∑ i : Fin p, g i • (V i + d i • V 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_add (g i) (V i) (d i • V 0)).symm
    rw [h1, h2, h3, hg]
  have hc := Fintype.linearIndependent_iff.mp V.linearIndependent c hsum
  have hg_ne : ∀ j : Fin p, j ≠ 0 → g j = 0 := fun j hj ↦ by simpa [c, hj] using hc j
  intro i; by_cases hi : i = 0
  · subst hi
    rw [Fintype.sum_eq_single 0 (fun j hj ↦ by rw [hg_ne j hj, zero_smul])] at hg
    exact (smul_eq_zero.mp hg).resolve_right h0
  · exact hg_ne i hi

private lemma linearIndependent_subtype_add_smul_zero [NeZero p]
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (d : Fin p → ℝ) :
    LinearIndependent ℝ (fun j : {i : Fin p // i ≠ 0} ↦ V j.1 + d j.1 • V 0) := by
  let d' : Fin p → ℝ := fun i ↦ if i = 0 then 0 else d i
  have hli := (linearIndependent_add_smul_zero_of_ne_zero V d'
    (by simp [d', V.ne_zero 0])).comp (Subtype.val : {i : Fin p // i ≠ 0} → Fin p)
    Subtype.val_injective
  rwa [show ((fun i : Fin p ↦ V i + d' i • V 0) ∘ Subtype.val) =
    (fun j : {i : Fin p // i ≠ 0} ↦ V j.1 + d j.1 • V 0) from
    funext fun j ↦ by simp [Function.comp_apply, d', j.2]] at hli

/-- Lemma 8(i): if `V` is a basis of `EuclideanSpace ℝ (Fin p)` with `V 0 = v` (`N₁ v ≤ 1`,
`⟪a, v⟫_ℝ = N₁.dualInner a`) and `vCF 0 = V 0 + cfStepSize a b N₁ (V 0) • v ≠ 0`, then all `vCF i`
are optimal counterfactuals and form a linearly independent family of `p` vectors. -/
theorem cf_basis_linearIndependent_of_ne_zero [NeZero p]
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {v : EuclideanSpace ℝ (Fin p)} (hv_norm : N₁ v ≤ 1) (hv_inner : ⟪a, v⟫_ℝ = N₁.dualInner a)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (hV0 : V 0 = v)
    (hvCF0 : V 0 + cfStepSize a b N₁ (V 0) • v ≠ 0) :
    let vCF : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦ V i + cfStepSize a b N₁ (V i) • v
    (∀ i : Fin p, IsOptimalCF a b N₁ (V i) (vCF i)) ∧ LinearIndependent ℝ vCF := by
  refine ⟨fun i ↦ isOptimalCF_add_cfStepSize_smul ha hN₁ hv_norm hv_inner (V i), ?_⟩
  subst hV0
  exact linearIndependent_add_smul_zero_of_ne_zero V (fun i ↦ cfStepSize a b N₁ (V i)) hvCF0

/-- Lemma 8(ii): if `V` is a basis of `EuclideanSpace ℝ (Fin p)` with `V 0 = v` (`N₁ v ≤ 1`,
`⟪a, v⟫_ℝ = N₁.dualInner a`) and `vCF 0 = 0`, then `b = 0`, all `vCF i` are optimal
counterfactuals, and `{vCF i | i ≠ 0}` is linearly independent. -/
theorem cf_basis_linearIndependent_of_eq_zero [NeZero p]
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {v : EuclideanSpace ℝ (Fin p)} (hv_norm : N₁ v ≤ 1) (hv_inner : ⟪a, v⟫_ℝ = N₁.dualInner a)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (hV0 : V 0 = v)
    (hvCF0 : V 0 + cfStepSize a b N₁ (V 0) • v = 0) :
    let vCF : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦ V i + cfStepSize a b N₁ (V i) • v
    (∀ i : Fin p, IsOptimalCF a b N₁ (V i) (vCF i)) ∧
      b = 0 ∧ LinearIndependent ℝ (fun j : {i : Fin p // i ≠ 0} ↦ vCF j.1) := by
  have hopt : ∀ i : Fin p, IsOptimalCF a b N₁ (V i) (V i + cfStepSize a b N₁ (V i) • v) :=
    fun i ↦ isOptimalCF_add_cfStepSize_smul ha hN₁ hv_norm hv_inner (V i)
  have hb0 : b = 0 := eq_zero_of_isOptimalCF_zero ha hN₁ (hvCF0 ▸ hopt 0)
  subst hV0
  exact ⟨hopt, hb0, linearIndependent_subtype_add_smul_zero V (fun i ↦ cfStepSize a b N₁ (V i))⟩

/-! ### 2. Gram–Schmidt Basis Extension, Algorithm 1, and Theorem 9 -/

/-- Counterfactual query mechanism moving every input along a fixed dual-norm maximizer `v` via
`qCF x = x + cfStepSize a b N₁ x • v` as in Lemma 7 and Lemma 8. -/
def IsDirectionalCFMechanism (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (v : EuclideanSpace ℝ (Fin p))
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : Prop :=
  N₁ v ≤ 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a ∧ ∀ x, qCF x = x + cfStepSize a b N₁ x • v

theorem isDirectionalCFMechanism_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (v : EuclideanSpace ℝ (Fin p))
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    IsDirectionalCFMechanism a b N₁ v qCF =
      (N₁ v ≤ 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a ∧ ∀ x, qCF x = x + cfStepSize a b N₁ x • v) := by rfl

@[simp, grind =]
theorem isDirectionalCFMechanism_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {v : EuclideanSpace ℝ (Fin p)}
    {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} :
    IsDirectionalCFMechanism a b N₁ v qCF ↔
      N₁ v ≤ 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a ∧ ∀ x, qCF x = x + cfStepSize a b N₁ x • v := by rfl

/-- Every directional counterfactual mechanism (`a ≠ 0`, `N₁.IsNorm`) is a valid counterfactual
query mechanism (`IsCFMechanism`). -/
theorem IsDirectionalCFMechanism.isCFMechanism {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {v : EuclideanSpace ℝ (Fin p)} {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hDir : IsDirectionalCFMechanism a b N₁ v qCF) : IsCFMechanism a b N₁ qCF := by
  rcases hDir with ⟨hv_le, hv_eq, hq⟩
  exact isCFMechanism_iff.mpr fun x ↦ hq x ▸ isOptimalCF_add_cfStepSize_smul ha hN₁ hv_le hv_eq x

/-- Every norm `N₁` (`N₁.IsNorm`) and nonzero normal `a ≠ 0` admits a directional counterfactual
query mechanism. -/
theorem exists_isDirectionalCFMechanism {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) :
    ∃ (v : EuclideanSpace ℝ (Fin p)) (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)),
      IsDirectionalCFMechanism a b N₁ v qCF ∧ IsCFMechanism a b N₁ qCF := by
  obtain ⟨v, hv_le, hv_eq⟩ := hN₁.exists_mem_closedBall_inner_eq_dualInner a
  have hDir : IsDirectionalCFMechanism a b N₁ v (fun x ↦ x + cfStepSize a b N₁ x • v) :=
    ⟨hv_le, hv_eq, fun _ ↦ rfl⟩
  exact ⟨v, _, hDir, hDir.isCFMechanism ha hN₁⟩

private noncomputable def rawSeedBasis [NeZero p] {w : EuclideanSpace ℝ (Fin p)} (hw : w ≠ 0) :
    Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) := by
  classical
  have hfilt_ne : (Finset.univ.filter fun k : Fin p ↦ w.ofLp k ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hw; ext k; simpa using hemp (Finset.mem_univ k)
  let k₀ : Fin p := (Finset.univ.filter fun k : Fin p ↦ w.ofLp k ≠ 0).min' hfilt_ne
  have hk₀ : w.ofLp k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hfilt_ne)).2
  let σ : Equiv.Perm (Fin p) := Equiv.swap 0 k₀
  let f : Fin p → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ if j = 0 then w else EuclideanSpace.single (σ j) 1
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 = 0 := by
      have hk_val := congr_fun (congr_arg WithLp.ofLp hc) k₀
      simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk_val
      rw [Fintype.sum_eq_single 0] at hk_val
      · simp only [f, ↓reduceIte, mul_eq_zero] at hk_val; exact hk_val.resolve_right hk₀
      · intro j hj
        have hσj : σ j ≠ k₀ := fun h ↦ hj (σ.injective (by simpa [σ] using h))
        simp [f, hj, Ne.symm hσj]
    intro j; by_cases hj : j = 0
    · exact hj ▸ hc0
    · have hj_val := congr_fun (congr_arg WithLp.ofLp hc) (σ j)
      simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hj_val
      rw [Fintype.sum_eq_single j] at hj_val
      · simpa [f, hj] using hj_val
      · intro j' hj'
        by_cases hj'0 : j' = 0
        · simp [hj'0, hc0]
        · have hσ_ne : σ j' ≠ σ j := fun h ↦ hj' (σ.injective h)
          simp [f, hj'0, Ne.symm hσ_ne]
  exact basisOfLinearIndependentOfCardEqFinrank' f hli (by simp)

/-- Gram–Schmidt orthogonal basis of `EuclideanSpace ℝ (Fin p)` whose initial vector (`0 : Fin p`)
is `w` whenever `w ≠ 0` (falling back to the standard basis when `w = 0`). -/
noncomputable def basisContaining [NeZero p] (w : EuclideanSpace ℝ (Fin p)) :
    Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) := by
  classical
  exact if hw : w ≠ 0 then InnerProductSpace.gramSchmidtBasis (rawSeedBasis hw)
    else (EuclideanSpace.basisFun (Fin p) ℝ).toBasis

/-- When `w ≠ 0`, the initial vector `basisContaining w 0` equals `w`. -/
@[simp]
theorem basisContaining_zero_apply [NeZero p] {w : EuclideanSpace ℝ (Fin p)} (hw : w ≠ 0) :
    basisContaining w 0 = w := by
  unfold basisContaining; split_ifs
  rw [InnerProductSpace.coe_gramSchmidtBasis, InnerProductSpace.gramSchmidt_def]
  have hemp : Finset.Iio (0 : Fin p) = ∅ := by ext i; simp
  rw [hemp, Finset.sum_empty, sub_zero]
  simp [rawSeedBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The vectors of `basisContaining w` are pairwise orthogonal in `EuclideanSpace ℝ (Fin p)`. -/
theorem basisContaining_pairwise_orthogonal [NeZero p] (w : EuclideanSpace ℝ (Fin p)) :
    Pairwise fun i j : Fin p ↦ ⟪basisContaining w i, basisContaining w j⟫_ℝ = 0 := by
  intro i j hij; unfold basisContaining; split_ifs with hw
  · rw [InnerProductSpace.coe_gramSchmidtBasis]
    exact InnerProductSpace.gramSchmidt_orthogonal ℝ (rawSeedBasis hw) hij
  · exact (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.2 hij

/-- Adaptive decision-tree representation of an algorithm issuing counterfactual oracle queries
and returning a value in `α`. -/
inductive CFQueryStrategy (p : ℕ) (α : Type*) where
  | done (result : α) : CFQueryStrategy p α
  | query (x : EuclideanSpace ℝ (Fin p))
      (cont : EuclideanSpace ℝ (Fin p) → CFQueryStrategy p α) : CFQueryStrategy p α

/-- Evaluates a counterfactual query strategy against an oracle `qCF`. -/
def CFQueryStrategy.eval (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {α : Type*} : CFQueryStrategy p α → α
  | .done result => result
  | .query x cont => (cont (qCF x)).eval qCF

/-- Exact list of counterfactual queries issued when executing a strategy against `qCF`. -/
def CFQueryStrategy.queriesUsed (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {α : Type*} : CFQueryStrategy p α → List (EuclideanSpace ℝ (Fin p))
  | .done _ => []
  | .query x cont => x :: (cont (qCF x)).queriesUsed qCF

/-- The output of `CFQueryStrategy.eval` depends solely on `qCF` evaluated at `queriesUsed`. -/
theorem CFQueryStrategy.eval_congr {α : Type*} (S : CFQueryStrategy p α)
    {qCF₁ qCF₂ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (h_eq : ∀ x ∈ S.queriesUsed qCF₁, qCF₁ x = qCF₂ x) :
    S.eval qCF₁ = S.eval qCF₂ := by
  induction S with
  | done _ => rfl
  | query x cont ih =>
    have hx : qCF₁ x = qCF₂ x := h_eq x List.mem_cons_self
    simp only [CFQueryStrategy.eval, hx]
    exact ih (qCF₂ x) fun z hz ↦ h_eq z (List.mem_cons_of_mem x (hx ▸ hz))

private def queryVecAux {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin p))
    (k : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) × ℝ) :
    CFQueryStrategy p (EuclideanSpace ℝ (Fin p) × ℝ) :=
  match n with
  | 0 => .done (k Fin.elim0)
  | m + 1 => .query (xs 0) fun y0 ↦
      queryVecAux (fun j : Fin m ↦ xs j.succ) fun ys ↦ k (Fin.cons y0 ys)

private lemma queryVecAux_eval {n : ℕ}
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xs : Fin n → EuclideanSpace ℝ (Fin p))
    (k : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) × ℝ) :
    (queryVecAux xs k).eval qCF = k (fun i ↦ qCF (xs i)) := by
  induction n with
  | zero => simp only [queryVecAux, CFQueryStrategy.eval]; congr; ext i; exact i.elim0
  | succ _ ih =>
    simp only [queryVecAux, CFQueryStrategy.eval, ih]
    congr; ext i; cases i using Fin.cases <;> rfl

private lemma queryVecAux_length {n : ℕ}
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xs : Fin n → EuclideanSpace ℝ (Fin p))
    (k : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) × ℝ) :
    ((queryVecAux xs k).queriesUsed qCF).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [queryVecAux, CFQueryStrategy.queriesUsed, ih]

/-- Solves the hyperplane recovery equations from `p` queried basis counterfactuals `vCF`:
solves `⟪aHat, vCF i⟫_ℝ - 1 = 0` when `vCF 0 ≠ 0` (`bHat = 1`), and picks a nonzero vector in
`homogeneousHyperplaneSubmodule (fun j : {i // i ≠ 0} ↦ vCF j.1)` when `vCF 0 = 0` (`bHat = 0`). -/
noncomputable def solveHyperplaneFromBasisCF [NeZero p]
    (vCF : Fin p → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) × ℝ := by
  classical
  exact if hli : vCF 0 ≠ 0 ∧ LinearIndependent ℝ vCF then
    (Classical.choose (exists_inner_sub_one_eq_zero_of_linearIndependent hli.2), 1)
  else if hhom : ∃ aHat ∈ homogeneousHyperplaneSubmodule (fun j : {i : Fin p // i ≠ 0} ↦ vCF j.1),
      aHat ≠ 0 then
    (Classical.choose hhom, 0)
  else (EuclideanSpace.single 0 1, 0)

private lemma equivalentHyperplane_solveHyperplaneFromBasisCF [NeZero p]
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {u : EuclideanSpace ℝ (Fin p)} {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hMech : IsDirectionalCFMechanism a b N₁ u qCF)
    {w : EuclideanSpace ℝ (Fin p)} (hw : w ≠ 0) {c : ℝ} (hc : c ≠ 0) (hw_eq : w = c • u) :
    let V := basisContaining w
    let out := solveHyperplaneFromBasisCF (fun i ↦ qCF (V i))
    EquivalentHyperplane a b out.1 out.2 := by
  rcases hMech with ⟨hu_le, hu_eq, hq⟩
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  have hu_ne : u ≠ 0 := fun h0 ↦ hw (by rw [hw_eq, h0, smul_zero])
  let V := basisContaining w
  have hV0 : V 0 = w := basisContaining_zero_apply hw
  let vCF : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦ qCF (V i)
  have hvCF_opt : ∀ i : Fin p, IsOptimalCF a b N₁ (V i) (vCF i) := fun i ↦ by
    dsimp only [vCF]; rw [hq (V i)]; exact isOptimalCF_add_cfStepSize_smul ha hN₁ hu_le hu_eq (V i)
  have hvCF_on : ∀ i : Fin p, ⟪a, vCF i⟫_ℝ - b = 0 := fun i ↦
    sub_eq_zero.mpr ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp (hvCF_opt i)).1
  have hvCF_shear : ∀ i : Fin p, vCF i = V i + (cfStepSize a b N₁ (V i) * c⁻¹) • V 0 := fun i ↦ by
    dsimp only [vCF]; rw [hq (V i), hV0, hw_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hvCF0_formula : vCF 0 = (b / N₁.dualInner a) • u := by
    dsimp only [vCF]; rw [hq (V 0), hV0, hw_eq]
    have hstep : cfStepSize a b N₁ (c • u) = (b - c * N₁.dualInner a) / N₁.dualInner a := by
      rw [cfStepSize_apply, real_inner_smul_right, hu_eq]
    have hscalar : c + (b - c * N₁.dualInner a) / N₁.dualInner a = b / N₁.dualInner a := by
      field_simp [hd_pos.ne']; ring
    rw [hstep, ← add_smul, hscalar]
  change EquivalentHyperplane a b (solveHyperplaneFromBasisCF vCF).1
    (solveHyperplaneFromBasisCF vCF).2
  by_cases hb : b ≠ 0
  · have hvCF0_ne : vCF 0 ≠ 0 := by
      rw [hvCF0_formula]; exact smul_ne_zero (div_ne_zero hb hd_pos.ne') hu_ne
    have hli : LinearIndependent ℝ vCF := by
      have h0 : V 0 + (cfStepSize a b N₁ (V 0) * c⁻¹) • V 0 ≠ 0 := by rwa [← hvCF_shear 0]
      have hraw := linearIndependent_add_smul_zero_of_ne_zero V
        (fun i ↦ cfStepSize a b N₁ (V i) * c⁻¹) h0
      rwa [show (fun i ↦ V i + (cfStepSize a b N₁ (V i) * c⁻¹) • V 0) = vCF from
        funext fun i ↦ (hvCF_shear i).symm] at hraw
    have hout : solveHyperplaneFromBasisCF vCF =
        (Classical.choose (exists_inner_sub_one_eq_zero_of_linearIndependent hli), 1) := by
      unfold solveHyperplaneFromBasisCF
      simp only [ne_eq, hvCF0_ne, not_false_eq_true, hli, and_self, ↓reduceDIte]
    rw [hout]
    exact equivalentHyperplane_of_linearIndependent_points hb hli hvCF_on one_ne_zero
      (Classical.choose_spec (exists_inner_sub_one_eq_zero_of_linearIndependent hli))
  · push Not at hb
    have hvCF0_zero : vCF 0 = 0 := by rw [hvCF0_formula, hb, zero_div, zero_smul]
    have hli_sub : LinearIndependent ℝ (fun j : {i : Fin p // i ≠ 0} ↦ vCF j.1) := by
      have hraw := linearIndependent_subtype_add_smul_zero V
        (fun i ↦ cfStepSize a b N₁ (V i) * c⁻¹)
      rwa [show (fun j : {i : Fin p // i ≠ 0} ↦ V j.1 + (cfStepSize a b N₁ (V j.1) * c⁻¹) • V 0) =
        (fun j : {i : Fin p // i ≠ 0} ↦ vCF j.1) from funext fun j ↦ (hvCF_shear j.1).symm] at hraw
    have ha_hom : a ∈ homogeneousHyperplaneSubmodule (fun j : {i : Fin p // i ≠ 0} ↦ vCF j.1) := by
      rw [mem_homogeneousHyperplaneSubmodule_iff]; intro j
      have h := hvCF_on j.1; rwa [hb, sub_zero] at h
    have hhom : ∃ aHat ∈ homogeneousHyperplaneSubmodule
        (fun j : {i : Fin p // i ≠ 0} ↦ vCF j.1), aHat ≠ 0 := ⟨a, ha_hom, ha⟩
    have hnot_cond : ¬ (vCF 0 ≠ 0 ∧ LinearIndependent ℝ vCF) := fun h ↦ h.1 hvCF0_zero
    have hout : solveHyperplaneFromBasisCF vCF = (Classical.choose hhom, 0) := by
      unfold solveHyperplaneFromBasisCF; simp only [hnot_cond, hhom, ↓reduceDIte]
    have hcard : Fintype.card {i : Fin p // i ≠ 0} = Fintype.card (Fin (p - 1)) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Fintype.card_fin]
    obtain ⟨hchoose_mem, hchoose_ne⟩ := Classical.choose_spec hhom
    let e : Fin (p - 1) ≃ {i : Fin p // i ≠ 0} := (Fintype.equivOfCardEq hcard).symm
    have hli' : LinearIndependent ℝ (fun k : Fin (p - 1) ↦ vCF (e k).1) :=
      hli_sub.comp e e.injective
    have ha_hom' :
        a ∈ homogeneousHyperplaneSubmodule (fun k : Fin (p - 1) ↦ vCF (e k).1) :=
      mem_homogeneousHyperplaneSubmodule_iff.mpr fun k ↦
        mem_homogeneousHyperplaneSubmodule_iff.mp ha_hom (e k)
    have hchoose_mem' : Classical.choose hhom ∈
        homogeneousHyperplaneSubmodule (fun k : Fin (p - 1) ↦ vCF (e k).1) :=
      mem_homogeneousHyperplaneSubmodule_iff.mpr fun k ↦
        mem_homogeneousHyperplaneSubmodule_iff.mp hchoose_mem (e k)
    rw [hout]
    exact equivalentHyperplane_of_homogeneousHyperplaneSubmodule ha hb hli'
      (fun k ↦ mem_homogeneousHyperplaneSubmodule_iff.mp ha_hom' k) hchoose_mem' hchoose_ne

/-- Algorithm 1 counterfactual query strategy (`p + 1` queries): queries `EuclideanSpace.single 0 1`
and then queries the `p` vectors of `basisContaining (qCF (e^0) - e^0)`. -/
noncomputable def algCFNondiffStrategy (p : ℕ) [NeZero p] :
    CFQueryStrategy p (EuclideanSpace ℝ (Fin p) × ℝ) :=
  .query (EuclideanSpace.single 0 1) fun xCF0 ↦
    let V := basisContaining (xCF0 - EuclideanSpace.single 0 1)
    queryVecAux (fun i : Fin p ↦ V i) solveHyperplaneFromBasisCF

/-- Theorem 9: under a directional counterfactual mechanism `IsDirectionalCFMechanism a b N₁ u qCF`
with `qCF (EuclideanSpace.single 0 1) ≠ EuclideanSpace.single 0 1`, Algorithm 1 issues `p + 1`
counterfactual queries and returns `(aHat, bHat)` defining an equivalent hyperplane to `(a, b)`. -/
theorem cf_nondiff_extract_hyperplane [NeZero p] {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {u : EuclideanSpace ℝ (Fin p)} {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hMech : IsDirectionalCFMechanism a b N₁ u qCF)
    (he0 : qCF (EuclideanSpace.single 0 1) ≠ EuclideanSpace.single 0 1) :
    ((algCFNondiffStrategy p).queriesUsed qCF).length = p + 1 ∧
      let out := (algCFNondiffStrategy p).eval qCF
      EquivalentHyperplane a b out.1 out.2 := by
  refine ⟨by simp [algCFNondiffStrategy, CFQueryStrategy.queriesUsed, queryVecAux_length], ?_⟩
  dsimp only [algCFNondiffStrategy, CFQueryStrategy.eval]; rw [queryVecAux_eval]
  let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single 0 1
  have hw : qCF e0 - e0 ≠ 0 := sub_ne_zero.mpr he0
  have hw_eq : qCF e0 - e0 = cfStepSize a b N₁ e0 • u := by rw [hMech.2.2 e0, add_sub_cancel_left]
  have hc : cfStepSize a b N₁ e0 ≠ 0 := fun hc0 ↦ hw (by rw [hw_eq, hc0, zero_smul])
  exact equivalentHyperplane_solveHyperplaneFromBasisCF ha hN₁ hMech hw hc hw_eq

private def lastFin (p : ℕ) [NeZero p] : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) zero_lt_one⟩

private noncomputable def lastCoordRecovery (p : ℕ) [NeZero p]
    (z v0 : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) × ℝ := by
  classical
  exact if v0 = 0 then (EuclideanSpace.single (lastFin p) 1, 0)
  else
    let y : EuclideanSpace ℝ (Fin p) := if v0.ofLp (lastFin p) ≠ 0 then v0 else z
    let pts : Fin p → EuclideanSpace ℝ (Fin p) :=
      fun i ↦ if i = lastFin p then y else EuclideanSpace.single i 1
    if hli : LinearIndependent ℝ pts then
      (Classical.choose (exists_inner_sub_one_eq_zero_of_linearIndependent hli), 1)
    else (EuclideanSpace.single (lastFin p) 1, 1)

private noncomputable def scanBasisStrategy (p : ℕ) [NeZero p] :
    (k : ℕ) → k < p → CFQueryStrategy p (EuclideanSpace ℝ (Fin p) × ℝ)
  | k, hk =>
    let ek : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨k, hk⟩ 1
    .query ek fun xCFk ↦ by
      classical
      exact if p = 1 then
        .done (if xCFk = 0 then (ek, 0) else ((xCFk.ofLp ⟨k, hk⟩)⁻¹ • ek, 1))
      else if xCFk ≠ ek then
        if k + 1 < p then
          let V := basisContaining (xCFk - ek)
          queryVecAux (fun i : Fin p ↦ V i) solveHyperplaneFromBasisCF
        else .query (xCFk - ek) fun v0 ↦ .done (lastCoordRecovery p xCFk v0)
      else if hk_next : k + 1 < p then scanBasisStrategy p (k + 1) hk_next
      else .done (WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ)), 1)
termination_by k _ => p - k

/-- General Algorithm 1 strategy without assuming `qCF (e^0) ≠ e^0`, scanning standard basis
vectors and requiring at most `2 * p - 1` counterfactual queries in the worst case. -/
noncomputable def algCFNondiffGeneralStrategy (p : ℕ) [NeZero p] :
    CFQueryStrategy p (EuclideanSpace ℝ (Fin p) × ℝ) :=
  scanBasisStrategy p 0 (NeZero.pos p)

private lemma scanBasisStrategy_length_le [NeZero p]
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k < p) :
    k + ((scanBasisStrategy p k hk).queriesUsed qCF).length ≤ 2 * p - 1 := by
  induction hk_fuel : p - k generalizing k with
  | zero => omega
  | succ m ih =>
    unfold scanBasisStrategy; simp only [CFQueryStrategy.queriesUsed]; split_ifs
    all_goals simp only [CFQueryStrategy.queriesUsed, List.length_cons, List.length_nil,
      queryVecAux_length]
    all_goals try omega
    have := ih (k + 1) ‹k + 1 < p› (by omega); omega

private lemma equivalentHyperplane_lastCoordRecovery [NeZero p]
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {u : EuclideanSpace ℝ (Fin p)} {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hMech : IsDirectionalCFMechanism a b N₁ u qCF)
    (hprev : ∀ j : Fin p, j.1 < p - 1 → ⟪a, EuclideanSpace.single j 1⟫_ℝ = b)
    (hne : qCF (EuclideanSpace.single (lastFin p) 1) ≠ EuclideanSpace.single (lastFin p) 1) :
    let ek := EuclideanSpace.single (lastFin p) 1
    let z := qCF ek
    let out := lastCoordRecovery p z (qCF (z - ek))
    EquivalentHyperplane a b out.1 out.2 := by
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  let ek : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single (lastFin p) 1
  let z : EuclideanSpace ℝ (Fin p) := qCF ek
  let w : EuclideanSpace ℝ (Fin p) := z - ek
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hw_eq : w = cfStepSize a b N₁ ek • u := by
    dsimp only [w, z]; rw [hMech.2.2 ek, add_sub_cancel_left]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hw (by rw [hw_eq, hu0, smul_zero])
  have hz_on : ⟪a, z⟫_ℝ = b := ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp
    (isCFMechanism_iff.mp (hMech.isCFMechanism ha hN₁) ek)).1
  let v0 : EuclideanSpace ℝ (Fin p) := qCF w
  have hv0_formula : v0 = (b / N₁.dualInner a) • u := by
    dsimp only [v0]; rw [hMech.2.2 w, hw_eq]
    have hstep : cfStepSize a b N₁ (cfStepSize a b N₁ ek • u) =
        (b - cfStepSize a b N₁ ek * N₁.dualInner a) / N₁.dualInner a := by
      rw [cfStepSize_apply, real_inner_smul_right, hMech.2.1]
    have hsc : cfStepSize a b N₁ ek +
        (b - cfStepSize a b N₁ ek * N₁.dualInner a) / N₁.dualInner a =
        b / N₁.dualInner a := by field_simp [hd_pos.ne']; ring
    rw [hstep, ← add_smul, hsc]
  have hv0_on : ⟪a, v0⟫_ℝ = b := by
    rw [hv0_formula, real_inner_smul_right, hMech.2.1, div_mul_cancel₀ _ hd_pos.ne']
  change EquivalentHyperplane a b (lastCoordRecovery p z v0).1 (lastCoordRecovery p z v0).2
  by_cases hv0_z : v0 = 0
  · have hout : lastCoordRecovery p z v0 = (EuclideanSpace.single (lastFin p) 1, 0) := by
      unfold lastCoordRecovery; simp only [hv0_z, ↓reduceIte]
    rw [hout]
    have hb0 : b = 0 := by
      by_contra hb_ne
      exact (smul_ne_zero (div_ne_zero hb_ne hd_pos.ne') hu_ne) (hv0_formula.symm.trans hv0_z)
    have ha_coord : ∀ j : Fin p, j ≠ lastFin p → a.ofLp j = 0 := fun j hj ↦ by
      have hj_lt : j.1 < p - 1 := by have : j.1 ≠ p - 1 := fun h ↦ hj (Fin.ext h); omega
      have h := hprev j hj_lt
      rw [hb0, PiLp.inner_apply, Fintype.sum_eq_single j (fun i hi ↦ by simp [hi])] at h
      simpa using h
    have ha_last : a.ofLp (lastFin p) ≠ 0 := fun h0 ↦ ha (by
      ext j; by_cases hj : j = lastFin p
      · exact hj ▸ h0
      · exact ha_coord j hj)
    have hsingle_eq : EuclideanSpace.single (lastFin p) (1 : ℝ) = (a.ofLp (lastFin p))⁻¹ • a := by
      ext j; by_cases hj : j = lastFin p
      · subst hj; simp [inv_mul_cancel₀ ha_last]
      · simp [hj, ha_coord j hj]
    rw [hb0, hsingle_eq]; simpa using equivalentHyperplane_of_smul (inv_ne_zero ha_last) a 0
  · have hb_ne : b ≠ 0 := fun hb0 ↦ hv0_z (by rw [hv0_formula, hb0, zero_div, zero_smul])
    let y : EuclideanSpace ℝ (Fin p) := if v0.ofLp (lastFin p) ≠ 0 then v0 else z
    have hy_on : ⟪a, y⟫_ℝ = b := by
      dsimp only [y]; split_ifs
      · exact hv0_on
      · exact hz_on
    have hy_last : y.ofLp (lastFin p) ≠ 0 := by
      dsimp only [y]; split_ifs with hv_last
      · exact hv_last
      · push Not at hv_last
        have hu_last : u.ofLp (lastFin p) = 0 := by
          have hval := congr_fun (congr_arg WithLp.ofLp hv0_formula) (lastFin p)
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv_last] at hval
          exact (mul_eq_zero.mp hval.symm).resolve_left (div_ne_zero hb_ne hd_pos.ne')
        have hw_last : w.ofLp (lastFin p) = 0 := by
          have hval := congr_fun (congr_arg WithLp.ofLp hw_eq) (lastFin p)
          simpa [hu_last] using hval
        have hz_eq : z = ek + w := by dsimp only [w]; abel
        rw [hz_eq]; simp [ek, hw_last]
    let pts : Fin p → EuclideanSpace ℝ (Fin p) :=
      fun i ↦ if i = lastFin p then y else EuclideanSpace.single i 1
    have hli : LinearIndependent ℝ pts := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg_last : g (lastFin p) = 0 := by
        have hval := congr_fun (congr_arg WithLp.ofLp hg) (lastFin p)
        simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hval
        rw [Fintype.sum_eq_single (lastFin p)] at hval
        · simp only [pts, ↓reduceIte, mul_eq_zero] at hval; exact hval.resolve_right hy_last
        · intro j hj; simp [pts, hj]
      intro j; by_cases hj : j = lastFin p
      · exact hj ▸ hg_last
      · have hval := congr_fun (congr_arg WithLp.ofLp hg) j
        simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hval
        rw [Fintype.sum_eq_single j] at hval
        · simpa [pts, hj] using hval
        · intro i hi
          by_cases hi_last : i = lastFin p
          · simp [hi_last, hg_last]
          · simp [pts, hi_last, Ne.symm hi]
    have hpts_on : ∀ i : Fin p, ⟪a, pts i⟫_ℝ - b = 0 := fun i ↦ by
      dsimp only [pts]; split_ifs with hi
      · linarith [hy_on]
      · have hi_lt : i.1 < p - 1 := by have : i.1 ≠ p - 1 := fun h ↦ hi (Fin.ext h); omega
        linarith [hprev i hi_lt]
    have hout : lastCoordRecovery p z v0 =
        (Classical.choose (exists_inner_sub_one_eq_zero_of_linearIndependent hli), 1) := by
      unfold lastCoordRecovery; classical
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hv0_z]
      change (if hli' : LinearIndependent ℝ pts then
        (Classical.choose (exists_inner_sub_one_eq_zero_of_linearIndependent hli'), 1)
        else (EuclideanSpace.single (lastFin p) 1, 1)) = _
      simp only [hli, ↓reduceDIte]
    rw [hout]
    exact equivalentHyperplane_of_linearIndependent_points hb_ne hli hpts_on one_ne_zero
      (Classical.choose_spec (exists_inner_sub_one_eq_zero_of_linearIndependent hli))

/-- Removing the assumption `qCF (e^0) ≠ e^0` in Theorem 9, `algCFNondiffGeneralStrategy` uses at
most `2 * p - 1` counterfactual queries and recovers an equivalent hyperplane to `(a, b)`. -/
theorem cf_nondiff_extract_hyperplane_general [NeZero p] {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) {b : ℝ} {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {u : EuclideanSpace ℝ (Fin p)} {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hMech : IsDirectionalCFMechanism a b N₁ u qCF) :
    ((algCFNondiffGeneralStrategy p).queriesUsed qCF).length ≤ 2 * p - 1 ∧
      let out := (algCFNondiffGeneralStrategy p).eval qCF
      EquivalentHyperplane a b out.1 out.2 := by
  refine ⟨by simpa [algCFNondiffGeneralStrategy] using
    scanBasisStrategy_length_le qCF 0 (NeZero.pos p), ?_⟩
  have hCF_all : IsCFMechanism a b N₁ qCF := hMech.isCFMechanism ha hN₁
  suffices hrec : ∀ (k : ℕ) (hk : k < p),
      (∀ j : Fin p, j.1 < k → ⟪a, EuclideanSpace.single j 1⟫_ℝ = b) →
      let out := (scanBasisStrategy p k hk).eval qCF; EquivalentHyperplane a b out.1 out.2 by
    exact hrec 0 (NeZero.pos p) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
  intro k hk hprev
  induction hk_fuel : p - k generalizing k with
  | zero => omega
  | succ m ih =>
    unfold scanBasisStrategy; simp only [CFQueryStrategy.eval]
    let ek : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨k, hk⟩ 1
    let z : EuclideanSpace ℝ (Fin p) := qCF ek
    have hek_def : EuclideanSpace.single ⟨k, hk⟩ 1 = ek := rfl
    have hz_def : qCF ek = z := rfl
    have hz_opt : IsOptimalCF a b N₁ ek z := isCFMechanism_iff.mp hCF_all ek
    have hz_on : ⟪a, z⟫_ℝ = b := ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hz_opt).1
    by_cases hp1 : p = 1
    · subst hp1; have hk0 : k = 0 := by omega
      subst hk0; simp only [↓reduceIte, CFQueryStrategy.eval, hek_def, hz_def]
      have ha0 : a.ofLp 0 ≠ 0 := fun h0 ↦ ha (by ext i; fin_cases i; exact h0)
      have hz_coord : a.ofLp 0 * z.ofLp 0 = b := by
        rw [← hz_on, PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
      by_cases hz0 : z = 0
      · simp only [hz0, ↓reduceIte]; have hb0 : b = 0 := by simp [← hz_coord, hz0]
        have ha_eq : ek = (a.ofLp 0)⁻¹ • a := by ext i; fin_cases i; simp [ek, inv_mul_cancel₀ ha0]
        rw [hb0, ha_eq]; simpa using equivalentHyperplane_of_smul (inv_ne_zero ha0) a 0
      · simp only [hz0, ↓reduceIte]
        have hz0_c : z.ofLp 0 ≠ 0 := fun h0 ↦ hz0 (by ext i; fin_cases i; exact h0)
        have hb_ne : b ≠ 0 := by rw [← hz_coord]; exact mul_ne_zero ha0 hz0_c
        have haHat_eq : (z.ofLp 0)⁻¹ • ek = b⁻¹ • a := by
          ext i; rw [Subsingleton.elim i 0]; have hek0 : ek.ofLp 0 = 1 := by simp [ek]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hek0, mul_one, ← hz_coord]
          field_simp [ha0, hz0_c]
        have h := equivalentHyperplane_of_smul (inv_ne_zero hb_ne) a b
        rwa [← haHat_eq, inv_mul_cancel₀ hb_ne] at h
    · simp only [hp1, ↓reduceIte, hek_def, hz_def]
      by_cases hne : z ≠ ek
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        by_cases hk_lt : k + 1 < p
        · simp only [hk_lt, ↓reduceIte, queryVecAux_eval]
          have hw : z - ek ≠ 0 := sub_ne_zero.mpr hne
          have hw_eq : z - ek = cfStepSize a b N₁ ek • u := by
            dsimp only [z]; rw [hMech.2.2 ek, add_sub_cancel_left]
          have hc : cfStepSize a b N₁ ek ≠ 0 := fun hc0 ↦ hw (by rw [hw_eq, hc0, zero_smul])
          exact equivalentHyperplane_solveHyperplaneFromBasisCF ha hN₁ hMech hw hc hw_eq
        · simp only [hk_lt, ↓reduceIte, CFQueryStrategy.eval]
          have hk_eq : (⟨k, hk⟩ : Fin p) = lastFin p := Fin.ext (by change k = p - 1; omega)
          have hprev' : ∀ j : Fin p, j.1 < p - 1 → ⟪a, EuclideanSpace.single j 1⟫_ℝ = b :=
            fun j hj ↦ hprev j (by omega)
          have hne' : qCF (EuclideanSpace.single (lastFin p) 1) ≠
              EuclideanSpace.single (lastFin p) 1 := by simpa [ek, z, hk_eq] using hne
          simpa [ek, z, hk_eq] using
            equivalentHyperplane_lastCoordRecovery ha hN₁ hMech hprev' hne'
      · push Not at hne; simp only [hne, ne_self_iff_false, ↓reduceIte]
        have hek_on : ⟪a, ek⟫_ℝ = b := (hz_opt.eq_self_iff hN₁).mp hne
        by_cases hk_next : k + 1 < p
        · simp only [hk_next, ↓reduceDIte]
          refine ih (k + 1) hk_next (fun j hj ↦ ?_) (by omega)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hprev j hlt
          · exact (Fin.ext heq : j = ⟨k, hk⟩) ▸ hek_on
        · simp only [hk_next, ↓reduceDIte, CFQueryStrategy.eval]
          have ha_coord : ∀ j : Fin p, a.ofLp j = b := fun j ↦ by
            have h : ⟪a, EuclideanSpace.single j 1⟫_ℝ = b := by
              by_cases hj_lt : j.1 < k
              · exact hprev j hj_lt
              · exact (Fin.ext (by change j.1 = k; have := j.2; omega) : j = ⟨k, hk⟩) ▸ hek_on
            rw [PiLp.inner_apply, Fintype.sum_eq_single j (fun i hi ↦ by simp [hi])] at h
            simpa using h
          have hb_ne : b ≠ 0 := fun hb0 ↦ ha (by ext j; simp [ha_coord j, hb0])
          have hones : WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ)) = b⁻¹ • a := by
            ext j; simp [ha_coord j, inv_mul_cancel₀ hb_ne]
          have h := equivalentHyperplane_of_smul (inv_ne_zero hb_ne) a b
          rwa [← hones, inv_mul_cancel₀ hb_ne] at h

/-! ### 3. Planar `ℓ₁` Tie-Breaking Counterexample and 2D `ℓ_∞` Example -/

private lemma dualInner_lpSeminorm_one_ones_fin2 :
    (EuclideanSpace.lpSeminorm (Fin 2) 1).dualInner !₂[(1 : ℝ), 1] = 1 := by
  rw [EuclideanSpace.dualInner_lpSeminorm_one]
  apply le_antisymm
  · rw [EuclideanSpace.lpSeminorm_top_apply]; refine ciSup_le fun i ↦ ?_; fin_cases i <;> norm_num
  · simpa [EuclideanSpace.lpSeminorm_apply, Real.norm_eq_abs] using PiLp.norm_apply_le
      (WithLp.toLp ∞ (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)).ofLp) (0 : Fin 2)

/-- Explicit planar `ℓ₁` counterfactual mechanism demonstrating that without consistent
directional selection (`IsDirectionalCFMechanism`), tie-breaking among multiple optimal
counterfactuals can map `e^0 = !₂[1, 0]` and every vector of the Gram–Schmidt basis `V` of
`v^0 = qCF e^0 - e^0 = !₂[1/2, 3/2]` (as well as `!₂[9/10, -3/10]` and `!₂[3/10, -1/10]`) to the
single point `!₂[3/2, 3/2]`, making `{qCF (V 0), qCF (V 1)}` linearly dependent and admitting
non-equivalent solutions `(!₂[2, 0], 3)` to equation `\eqref{eq:syst_eq_CF}`. -/
theorem counterexample_thm_CF_nondiff_tie_breaking :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]; let b : ℝ := 3
    let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpSeminorm (Fin 2) 1
    let qCF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      if x.ofLp 0 ≤ 3 / 2 ∧ x.ofLp 1 ≤ 3 / 2 then !₂[(3 / 2 : ℝ), 3 / 2]
      else x + cfStepSize a b N₁ x • !₂[(1 : ℝ), 0]
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v0 : EuclideanSpace ℝ (Fin 2) := qCF e0 - e0; let V := basisContaining v0
    a ≠ 0 ∧ N₁.IsNorm ∧ IsCFMechanism a b N₁ qCF ∧
      qCF e0 ≠ e0 ∧ v0 = !₂[(1 / 2 : ℝ), 3 / 2] ∧ qCF v0 = !₂[(3 / 2 : ℝ), 3 / 2] ∧
      qCF !₂[(9 / 10 : ℝ), -3 / 10] = !₂[(3 / 2 : ℝ), 3 / 2] ∧
      qCF !₂[(3 / 10 : ℝ), -1 / 10] = !₂[(3 / 2 : ℝ), 3 / 2] ∧
      (∀ i : Fin 2, qCF (V i) = !₂[(3 / 2 : ℝ), 3 / 2]) ∧
      ¬ LinearIndependent ℝ (fun i : Fin 2 ↦ qCF (V i)) ∧
      (∀ i : Fin 2, ⟪!₂[(2 : ℝ), 0], qCF (V i)⟫_ℝ - 3 = 0) ∧
      ¬ EquivalentHyperplane a b !₂[(2 : ℝ), 0] 3 := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpSeminorm (Fin 2) 1
  let qCF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if x.ofLp 0 ≤ 3 / 2 ∧ x.ofLp 1 ≤ 3 / 2 then !₂[(3 / 2 : ℝ), 3 / 2]
    else x + cfStepSize a 3 N₁ x • !₂[(1 : ℝ), 0]
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
  have hdual_a : N₁.dualInner a = 1 := dualInner_lpSeminorm_one_ones_fin2
  have hMech : IsCFMechanism a 3 N₁ qCF := by
    refine isCFMechanism_iff.mpr fun x ↦ ?_; dsimp only [qCF]; split_ifs with hx
    · rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual_a]
      refine ⟨by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a], ?_⟩; dsimp only [N₁]
      rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [a, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.inner_apply, one_mul, div_one]
      have h0 : |3 / 2 - x.ofLp 0| = 3 / 2 - x.ofLp 0 := abs_of_nonneg (by linarith [hx.1])
      have h1 : |3 / 2 - x.ofLp 1| = 3 / 2 - x.ofLp 1 := abs_of_nonneg (by linarith [hx.2])
      have h2 : |3 - (x.ofLp 0 + x.ofLp 1)| = 3 - (x.ofLp 0 + x.ofLp 1) :=
        abs_of_nonneg (by linarith [hx.1, hx.2])
      change |3 / 2 - x.ofLp 0| + |3 / 2 - x.ofLp 1| = |3 - (x.ofLp 0 + x.ofLp 1)|; linarith
    · refine isOptimalCF_add_cfStepSize_smul ha hN₁ ?_ ?_ x
      · dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num
      · rw [hdual_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hq_of_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      x.ofLp 0 ≤ 3 / 2 → x.ofLp 1 ≤ 3 / 2 → qCF x = !₂[(3 / 2 : ℝ), 3 / 2] := fun x h0 h1 ↦ by
    dsimp only [qCF]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨h0, h1⟩ hnot
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hqe0 : qCF e0 = !₂[(3 / 2 : ℝ), 3 / 2] :=
    hq_of_le e0 (by simp [e0]; norm_num) (by simp [e0]; norm_num)
  have he0_ne : qCF e0 ≠ e0 := fun h ↦ by
    rw [hqe0] at h; have hval := congr_fun (congr_arg WithLp.ofLp h) 1; simp [e0] at hval
  have hv0_eq : qCF e0 - e0 = !₂[(1 / 2 : ℝ), 3 / 2] := by
    rw [hqe0]; ext i; fin_cases i <;> simp [e0]; norm_num
  have hqv0 : qCF !₂[(1 / 2 : ℝ), 3 / 2] = !₂[(3 / 2 : ℝ), 3 / 2] :=
    hq_of_le _ (by norm_num) (by norm_num)
  let V := basisContaining (qCF e0 - e0)
  have hV_all : ∀ i : Fin 2, qCF (V i) = !₂[(3 / 2 : ℝ), 3 / 2] := by
    intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have h0 : V 0 = !₂[(1 / 2 : ℝ), 3 / 2] := by
        dsimp only [V]; rw [basisContaining_zero_apply (sub_ne_zero.mpr he0_ne), hv0_eq]
      rw [h0]; exact hqv0
    · have hw_ne : qCF e0 - e0 ≠ 0 := sub_ne_zero.mpr he0_ne
      have hV1_eq : V 1 = !₂[(-3 / 10 : ℝ), 1 / 10] := by
        have hdef : V = InnerProductSpace.gramSchmidtBasis (rawSeedBasis hw_ne) := by
          dsimp only [V]; unfold basisContaining
          simp only [ne_eq, hw_ne, not_false_eq_true, ↓reduceDIte]
        have hb1 : rawSeedBasis hw_ne 1 = !₂[(0 : ℝ), 1] := by
          let S : Finset (Fin 2) := Finset.univ.filter fun k : Fin 2 ↦ (qCF e0 - e0).ofLp k ≠ 0
          have h0_mem : (0 : Fin 2) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hv0_eq]; norm_num
          have hmin : S.min' ⟨0, h0_mem⟩ = 0 :=
            le_antisymm (Finset.min'_le S 0 h0_mem) (Fin.zero_le _)
          have hraw : rawSeedBasis hw_ne 1 =
              EuclideanSpace.single (Equiv.swap 0 (S.min' ⟨0, h0_mem⟩) 1) 1 := by
            simp [rawSeedBasis, coe_basisOfLinearIndependentOfCardEqFinrank', S]
          rw [hraw, hmin]; ext j; fin_cases j <;> simp
        have hgs := InnerProductSpace.gramSchmidt_def'' ℝ (rawSeedBasis hw_ne) (1 : Fin 2)
        have hIio : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> decide
        have hgs0 : InnerProductSpace.gramSchmidt ℝ (rawSeedBasis hw_ne) 0 =
            !₂[(1 / 2 : ℝ), 3 / 2] := by
          rw [← InnerProductSpace.coe_gramSchmidtBasis, ← hdef]
          dsimp only [V]; rw [basisContaining_zero_apply hw_ne, hv0_eq]
        rw [hIio, Finset.sum_singleton, hgs0, hb1] at hgs
        have hgs1 : V 1 = InnerProductSpace.gramSchmidt ℝ (rawSeedBasis hw_ne) 1 := by
          rw [hdef, InnerProductSpace.coe_gramSchmidtBasis]
        have hip : ⟪!₂[(1 / 2 : ℝ), 3 / 2], !₂[(0 : ℝ), 1]⟫_ℝ = 3 / 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
        have hnsq : ‖(!₂[(1 / 2 : ℝ), 3 / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 / 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
        rw [hip, RCLike.ofReal_real_eq_id] at hgs; dsimp only [id] at hgs
        rw [hnsq, ← hgs1] at hgs
        ext j; have hj := congr_fun (congr_arg WithLp.ofLp hgs) j
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> { simp at hj ⊢; linarith }
      rw [hV1_eq]; exact hq_of_le _ (by norm_num) (by norm_num)
  have hnot_li : ¬ LinearIndependent ℝ (fun i : Fin 2 ↦ qCF (V i)) := fun hli ↦
    absurd (hli.injective (show qCF (V 0) = qCF (V 1) by rw [hV_all 0, hV_all 1])) (by decide)
  have hbad_eq : ∀ i : Fin 2, ⟪!₂[(2 : ℝ), 0], qCF (V i)⟫_ℝ - 3 = 0 := fun i ↦ by
    rw [hV_all i, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hnot_equiv : ¬ EquivalentHyperplane a 3 !₂[(2 : ℝ), 0] 3 := fun heq ↦ by
    have hpt := (equivalentHyperplane_iff.mp heq !₂[(3 : ℝ), 0]).mpr
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a])
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hpt; norm_num at hpt
  exact ⟨ha, hN₁, hMech, he0_ne, hv0_eq, hv0_eq ▸ hqv0,
    hq_of_le _ (by norm_num) (by norm_num), hq_of_le _ (by norm_num) (by norm_num),
    hV_all, hnot_li, hbad_eq, hnot_equiv⟩

/-- Two-dimensional `ℓ_∞` counterfactual extraction example (`2 x₁ - x₂ = 3`): `!₂[2, 1]` is an
optimal counterfactual of `!₂[3, 0]`, `!₂[1, -1]` is an optimal counterfactual of `!₂[-1, 1]`,
the pair `{!₂[2, 1], !₂[1, -1]}` is linearly independent, and setting `bHat = 1` in
`2 a₁ + a₂ = bHat ∧ a₁ - a₂ = bHat` yields the unique equivalent hyperplane normal
`!₂[2 / 3, -1 / 3] = (1 / 3) • !₂[2, -1]` (correcting the printed sign `!₂[2 / 3, 1 / 3]`). -/
theorem example_cf_2d_linf :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), -1]
    let b : ℝ := 3
    let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpSeminorm (Fin 2) ∞
    let xF₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
    let xCF₁ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
    let xF₂ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 1]
    let xCF₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
    let aHat : EuclideanSpace ℝ (Fin 2) := !₂[(2 / 3 : ℝ), -1 / 3]
    IsOptimalCF a b N₁ xF₁ xCF₁ ∧ xCF₁ - xF₁ = xF₂ ∧ IsOptimalCF a b N₁ xF₂ xCF₂ ∧
      LinearIndependent ℝ ![xCF₁, xCF₂] ∧ ⟪aHat, xCF₁⟫_ℝ - 1 = 0 ∧ ⟪aHat, xCF₂⟫_ℝ - 1 = 0 ∧
      EquivalentHyperplane a b aHat 1 ∧ ¬ EquivalentHyperplane a b !₂[(2 / 3 : ℝ), 1 / 3] 1 := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), -1]
  let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpSeminorm (Fin 2) ∞
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
  have hdual_a : N₁.dualInner a = 3 := by
    dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_top,
      EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [a]
  have htop_eval : ∀ v : EuclideanSpace ℝ (Fin 2), N₁ v = max |v.ofLp 0| |v.ofLp 1| := fun v ↦ by
    dsimp only [N₁]; apply le_antisymm
    · rw [EuclideanSpace.lpSeminorm_top_apply]; refine ciSup_le fun i ↦ ?_; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_ <;> simpa [EuclideanSpace.lpSeminorm_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ v.ofLp) _
  have hCF₁ : IsOptimalCF a 3 N₁ !₂[(3 : ℝ), 0] !₂[(2 : ℝ), 1] := by
    rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual_a, htop_eval]
    refine ⟨?_, ?_⟩ <;> rw [PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num [a]
  have hsub₁ : (!₂[(2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - !₂[(3 : ℝ), 0] = !₂[(-1 : ℝ), 1] := by
    ext i; fin_cases i <;> norm_num
  have hCF₂ : IsOptimalCF a 3 N₁ !₂[(-1 : ℝ), 1] !₂[(1 : ℝ), -1] := by
    rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual_a, htop_eval]
    refine ⟨?_, ?_⟩ <;> rw [PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num [a]
  have hli : LinearIndependent ℝ ![( !₂[(2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)), !₂[1, -1]] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congr_fun (congr_arg WithLp.ofLp hg) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hg) 1
    simp [Fin.sum_univ_two] at h0 h1
    intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith
  have heq₁ :
      ⟪(!₂[(2 / 3 : ℝ), -1 / 3] : EuclideanSpace ℝ (Fin 2)), !₂[(2 : ℝ), 1]⟫_ℝ - 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have heq₂ :
      ⟪(!₂[(2 / 3 : ℝ), -1 / 3] : EuclideanSpace ℝ (Fin 2)), !₂[(1 : ℝ), -1]⟫_ℝ - 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hequiv : EquivalentHyperplane a 3 !₂[(2 / 3 : ℝ), -1 / 3] 1 := by
    have haHat : (!₂[(2 / 3 : ℝ), -1 / 3] : EuclideanSpace ℝ (Fin 2)) = (1 / 3 : ℝ) • a := by
      ext i; fin_cases i <;> norm_num [a]
    have hbHat : (1 : ℝ) = (1 / 3 : ℝ) * 3 := by norm_num
    have h := equivalentHyperplane_of_smul (by norm_num : (1 / 3 : ℝ) ≠ 0) a 3
    rwa [← haHat, ← hbHat] at h
  have hnot_typo : ¬ EquivalentHyperplane a 3 !₂[(2 / 3 : ℝ), 1 / 3] 1 := fun hbad ↦ by
    have hpt := (equivalentHyperplane_iff.mp hbad !₂[(1 : ℝ), -1]).mpr
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a])
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hpt; norm_num at hpt
  exact ⟨hCF₁, hsub₁, hCF₂, hli, heq₁, heq₂, hequiv, hnot_typo⟩

end Papers.arxiv_2602_09748
