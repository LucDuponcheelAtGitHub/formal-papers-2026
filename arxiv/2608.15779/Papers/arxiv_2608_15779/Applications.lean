module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Duan Tu, "On graphically
   local versions of metric embeddings", arXiv:2608.15779 (v1),
   https://arxiv.org/abs/2608.15779v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AspectRatio
public import Papers.arxiv_2608_15779.Defs

import PaperLib.Geometry.Metric.ExpanderDistortion
import PaperLib.Geometry.Metric.JohnsonLindenstraussOptimality
import Papers.arxiv_2608_15779.GeneralReduction
import Papers.arxiv_2608_15779.ReductionGraph

/-!
# Local Hilbert-Space Distortion and Local Johnson–Lindenstrauss Lower Bounds

This module formalizes the metric-embedding and dimension-reduction applications in Section 3.2 of
Vishesh Jain and Duan Tu, *"On graphically local versions of metric embeddings"*
(`arXiv:2608.15779v1`), under standard Lean axioms:

1. **Logarithmic $G$-local Hilbert-space distortion for degree-`3` graphs**:
   combining the Linial–London–Rabinovich expander Hilbert-space distortion lower bound at
   $N = \max(2, \lfloor \sqrt{n} \rfloor) = \Theta(\sqrt{n})$ with the general degree-`3`
   binary-tree and Kirkman-matching reduction yields a finite metric space `Z` with
   `(1 / 2) * n ≤ |Z| ≤ 3 * n` and a graph `G : SimpleGraph Z` of maximum degree at most `3` such
   that every `G`-local embedding of `Z` into any real inner product space `E` (covering both
   infinite-dimensional $\ell_2(\mathbb{N})$ and finite-dimensional $\ell_2^m$) incurs `G`-local
   distortion $\Omega(\log n)$.
2. **Optimal dimension lower bound for $G$-local Johnson–Lindenstrauss flattening**:
   combining the Larsen–Nelson optimal Johnson–Lindenstrauss lower bound at
   $n' = \lfloor \sqrt{n} \rfloor$ and parameter $4\varepsilon$, the Euclidean $\ell_2$ degree-`3`
   reduction at $D = 1 + 4\varepsilon$ and $\delta = \varepsilon$, and Johnson–Lindenstrauss
   flattening into $\mathbb{R}^d$ yields a finite subset $Z \subseteq \mathbb{R}^d$ with
   $|Z| = O(n)$, aspect ratio $O(\varepsilon^{-2} \log n)$, and a graph $G$ of maximum degree at
   most $3$ such that any `G`-local $(1 + \varepsilon)$-embedding $f : Z \to \mathbb{R}^m$ forces
   $m = \Omega_\eta(\varepsilon^{-2} \log n)$.

## Main declarations

- `Papers.arxiv_2608_15779.exists_degree_three_l2_local_distortion_omega_log`:
  existence of $\Theta(n)$-point metric spaces and degree-`3` graphs requiring $\Omega(\log n)$
  `G`-local distortion into every real inner product space `E` (stated for `IsLocalEmbedding`,
  `localEDistortion`, and `localDistortion`).
- `Papers.arxiv_2608_15779.equivSimpleGraph`,
  `Papers.arxiv_2608_15779.equivSimpleGraph_adj`,
  `Papers.arxiv_2608_15779.degree_equivSimpleGraph`:
  degree-preserving transport of a simple graph across a bijection.
- `Papers.arxiv_2608_15779.exists_degree_three_isLocalEmbedding_jl_dimension_lower_bound`,
  `Papers.arxiv_2608_15779.exists_degree_three_local_jl_dimension_lower_bound`:
  $\Omega_\eta(\varepsilon^{-2} \log n)$ target-dimension lower bound for degree-`3` graphically
  local $(1 + \varepsilon)$-embeddings in Euclidean space.

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.15779v1`):
- Corollary 3.5 (lines 783–792): `exists_degree_three_l2_local_distortion_omega_log`.
- Corollary 3.6 (lines 796–807 and 823–844):
  `equivSimpleGraph`, `degree_equivSimpleGraph`,
  `exists_degree_three_isLocalEmbedding_jl_dimension_lower_bound`,
  `exists_degree_three_local_jl_dimension_lower_bound`.

## Formalization Notes

See `README.md#formalization-notes`: Corollaries 3.5 and 3.6 state `∀ v : Z, G.degree v ≤ 3`,
matching the paper's `reductionGraph` construction (which has maximum degree `2` when `N = 2` for
`2 ≤ n ≤ 8` in Corollary 3.5, and uses a `2`-point degree-`1` fallback in Corollary 3.6's
bounded-`n` regime, while attaining degree `3` in the asymptotic regime).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_15779

/-! ### 1. Logarithmic Local Hilbert-Space Distortion for Degree-`3` Graphs -/

section HilbertDistortionLowerBound

private lemma nat_sqrt_reduction_bounds {n : ℕ} (hn : 2 ≤ n) :
    let N := max 2 (Nat.sqrt n)
    2 ≤ N ∧
    n ≤ 2 * (N * (2 * N - 1)) ∧
    N * (2 * N - 1) ≤ 3 * n ∧
    n ≤ N ^ 3 := by
  intro N
  have hN2 : 2 ≤ N := le_max_left 2 (Nat.sqrt n)
  have hsqrt_le : Nat.sqrt n ≤ N := le_max_right 2 (Nat.sqrt n)
  have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hn_le_N : n ≤ N ^ 2 + 2 * N := by
    have : n ≤ (Nat.sqrt n) ^ 2 + 2 * Nat.sqrt n := by nlinarith
    nlinarith
  have hlow : n ≤ 2 * (N * (2 * N - 1)) := by
    have : 2 * N - 1 + 1 = 2 * N := by omega
    nlinarith
  have hhigh : N * (2 * N - 1) ≤ 3 * n := by
    by_cases hle : Nat.sqrt n ≤ 2
    · have hNeq : N = 2 := max_eq_left hle
      rw [hNeq]; omega
    · push Not at hle
      have hNeq : N = Nat.sqrt n := max_eq_right (by omega)
      have hsq : N * N ≤ n := by rw [hNeq]; exact Nat.sqrt_le n
      have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
      nlinarith
  have hcube : n ≤ N ^ 3 := by
    have : 2 * N ≤ N ^ 2 := by nlinarith
    have : 2 * N ^ 2 ≤ N ^ 3 := by nlinarith
    nlinarith
  exact ⟨hN2, hlow, hhigh, hcube⟩

universe u in
/-- There exists an absolute constant `c₁ > 0` such that for every integer `n ≥ 2`, there exists a
finite metric space `Z` with `(1 / 2) * n ≤ Fintype.card Z ≤ 3 * n` and a graph
`G : SimpleGraph Z` of maximum degree at most `3` such that for every real inner product space `E`
(covering both $\ell_2(\mathbb{N})$ and finite-dimensional $\ell_2^m$), every `G`-local
`D'`-embedding `h : Z → E` satisfies `c₁ * Real.log n ≤ D'`, every map `h : Z → E` satisfies
`ENNReal.ofReal (c₁ * Real.log n) ≤ localEDistortion G h`, and every map `h : Z → E` admitting a
`G`-local embedding satisfies `c₁ * Real.log n ≤ localDistortion G h`. -/
theorem exists_degree_three_l2_local_distortion_omega_log :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : Fintype Z) (G : SimpleGraph Z)
        (_ : DecidableRel G.Adj),
        (1 / 2 : ℝ) * (n : ℝ) ≤ (Fintype.card Z : ℝ) ∧
        (Fintype.card Z : ℝ) ≤ 3 * (n : ℝ) ∧
        (∀ v : Z, G.degree v ≤ 3) ∧
        (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : Z → E) ⦃D' : ℝ⦄,
          IsLocalEmbedding G D' h → c₁ * Real.log (n : ℝ) ≤ D') ∧
        (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : Z → E),
          ENNReal.ofReal (c₁ * Real.log (n : ℝ)) ≤ localEDistortion G h) ∧
        (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : Z → E),
          (∃ D', IsLocalEmbedding G D' h) → c₁ * Real.log (n : ℝ) ≤ localDistortion G h) := by
  obtain ⟨c, hc, hLLR⟩ := Metric.linial_london_rabinovich_hilbert_distortion_lower_bound.{u}
  let c₁ : ℝ := min (1 / 6) (c / 12)
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by linarith)
  have hc₁_le : c₁ ≤ c / 12 := min_le_right _ _
  refine ⟨c₁, hc₁_pos, fun n hn ↦ ?_⟩
  let N : ℕ := max 2 (Nat.sqrt n)
  obtain ⟨hN2, hcard_lo, hcard_hi, hcube⟩ := nat_sqrt_reduction_bounds hn
  have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN2
  obtain ⟨instX, hX⟩ := hLLR N hN2
  let _ : MetricSpace (Fin N) := instX
  let D : ℝ := max 1 (c * Real.log (N : ℝ))
  have hD : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hδ₀ : (0 : ℝ) < 1 / 200 := by norm_num
  have hα : 0 < reductionStep (Fin N) D (1 / 200) := reductionStep_pos hD_pos hδ₀
  let instZ : MetricSpace (ReductionVertex (Fin N)) := linftyMetricSpace hα
  let _ : MetricSpace (ReductionVertex (Fin N)) := instZ
  have hcardZ : Fintype.card (ReductionVertex (Fin N)) = N * (2 * N - 1) := by
    rw [card_reductionVertex, Fintype.card_fin]
  have hlog_n : Real.log (n : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hcube_r : (n : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast hcube
    calc Real.log (n : ℝ) ≤ Real.log ((N : ℝ) ^ 3) := Real.log_le_log (by positivity) hcube_r
      _ = 3 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hmain :
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (h : ReductionVertex (Fin N) → E) ⦃D' : ℝ⦄,
        IsLocalEmbedding (reductionGraph (Fin N)) D' h → c₁ * Real.log (n : ℝ) ≤ D' := by
    intro E _ _ h D' hloc
    have hD'_one : 1 ≤ D' := hloc.one_le
    have hquarter : c₁ * Real.log (n : ℝ) ≤ (c * Real.log (N : ℝ)) / 4 := by
      calc c₁ * Real.log (n : ℝ)
          ≤ c₁ * (3 * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlog_n hc₁_pos.le
        _ ≤ (c / 12) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hc₁_le (by positivity)
        _ = (c * Real.log (N : ℝ)) / 4 := by ring
    by_cases hD_case : c * Real.log (N : ℝ) ≤ 1
    · linarith
    · push Not at hD_case
      have hDeq : D = c * Real.log (N : ℝ) := max_eq_right hD_case.le
      have hsub : D - 1 / 200 ≤ D' :=
        sub_le_of_isLocalEmbedding_reductionGraph hD hδ₀ (by linarith)
          (fun _ _ htree ↦ dist_linfty_treeAdj_le hα htree) (dist_linfty_leafVertex hα)
          (fun f D₀ hf ↦ by rw [hDeq]; exact hX f hf) hloc
      have hsub' : c * Real.log (N : ℝ) - 1 / 200 ≤ D' := by simpa only [hDeq] using hsub
      linarith
  refine ⟨ReductionVertex (Fin N), instZ, inferInstance, reductionGraph (Fin N), inferInstance,
    ?_, ?_, degree_reductionGraph_le_three, hmain,
    fun h ↦ ofReal_le_localEDistortion_of_forall fun _ hloc ↦ hmain h hloc,
    fun h hne ↦ le_localDistortion_of_forall_isLocalEmbedding hne fun _ hloc ↦ hmain h hloc⟩
  · rw [hcardZ]
    have hlo_r : (n : ℝ) ≤ 2 * ((N * (2 * N - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_lo
    linarith
  · rw [hcardZ]; exact_mod_cast hcard_hi

end HilbertDistortionLowerBound

/-! ### 2. Dimension Lower Bound for Local Johnson–Lindenstrauss Flattening -/

section LocalJLDimensionLowerBound

/-- Transport of a `SimpleGraph α` across an equivalence `e : α ≃ β`. -/
def equivSimpleGraph {α β : Type*} (e : α ≃ β) (G₀ : SimpleGraph α) : SimpleGraph β where
  Adj x y := G₀.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ G₀.adj_symm h⟩
  loopless := ⟨fun _ h ↦ G₀.loopless.irrefl _ h⟩

noncomputable instance instDecidableRelEquivSimpleGraphAdj {α β : Type*} (e : α ≃ β)
    (G₀ : SimpleGraph α) : DecidableRel (equivSimpleGraph e G₀).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Unapplied definitional unfolding of `(equivSimpleGraph e G₀).Adj`. -/
theorem equivSimpleGraph_adj_def {α β : Type*} (e : α ≃ β) (G₀ : SimpleGraph α) :
    (equivSimpleGraph e G₀).Adj = fun x y ↦ G₀.Adj (e.symm x) (e.symm y) := by rfl

/-- Adjacency characterization for `equivSimpleGraph`. -/
@[simp, grind =]
theorem equivSimpleGraph_adj {α β : Type*} (e : α ≃ β) (G₀ : SimpleGraph α) (x y : β) :
    (equivSimpleGraph e G₀).Adj x y ↔ G₀.Adj (e.symm x) (e.symm y) := by rfl

/-- Adjacency of forward images under `equivSimpleGraph`. -/
theorem equivSimpleGraph_adj_apply {α β : Type*} (e : α ≃ β) (G₀ : SimpleGraph α) (u v : α) :
    (equivSimpleGraph e G₀).Adj (e u) (e v) ↔ G₀.Adj u v := by simp

/-- Vertex degrees are preserved under `equivSimpleGraph`. -/
theorem degree_equivSimpleGraph {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G₀ : SimpleGraph α) [DecidableRel G₀.Adj]
    [DecidableRel (equivSimpleGraph e G₀).Adj] (x : β) :
    (equivSimpleGraph e G₀).degree x = G₀.degree (e.symm x) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : (equivSimpleGraph e G₀).neighborFinset x =
      (G₀.neighborFinset (e.symm x)).map e.toEmbedding := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, equivSimpleGraph_adj, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
      fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa using hu⟩
  rw [hmap, Finset.card_map]

private lemma log_le_rpow_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  rw [le_div_iff₀ ha, mul_comm, ← Real.log_rpow hx a]
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)

private lemma one_half_le_log_nat {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) (hexp2.trans (by exact_mod_cast hn))

private lemma local_jl_param_estimates {η : ℝ} (hη : 0 < η) {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {ε : ℝ} (hε_lo : (n : ℝ) ^ η / Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) < ε)
    (hε_hi : ε < 1 / 100) :
    let n' := Nat.sqrt n
    2 ≤ n' ∧
    0 < ε ∧
    4 * ε < 1 / 2 ∧
    8 * (n : ℝ) ^ (2 * η) ≤ (4 * ε) ^ 2 * (min n' d : ℝ) ∧
    2 ≤ (4 * ε) ^ 2 * (min n' d : ℝ) ∧
    2 * η * Real.log (n : ℝ) ≤ Real.log ((4 * ε) ^ 2 * (min n' d : ℝ)) ∧
    ε⁻¹ ^ 2 ≤ (n : ℝ) := by
  intro n'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpow_one : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow hn_one hη.le
  have hS_pos : 0 < min (Real.sqrt (n : ℝ)) (d : ℝ) := lt_min (Real.sqrt_pos.mpr hn_pos) hd_pos
  have hsqrtS_pos : 0 < Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) := Real.sqrt_pos.mpr hS_pos
  have hε_pos : 0 < ε := (div_pos (zero_lt_one.trans_le hpow_one) hsqrtS_pos).trans hε_lo
  have h4ε : 4 * ε < 1 / 2 := by linarith
  have hsqrtS_gt : 100 < Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) := by
    have h1 : 1 / Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) < 1 / 100 :=
      (div_le_div_of_nonneg_right hpow_one hsqrtS_pos.le).trans_lt (hε_lo.trans hε_hi)
    rw [div_lt_div_iff₀ hsqrtS_pos (by norm_num)] at h1; linarith
  have hS_gt : 10000 < min (Real.sqrt (n : ℝ)) (d : ℝ) := by
    have hsq : (100 : ℝ) ^ 2 < (Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ))) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos hsqrtS_pos]; exact hsqrtS_gt)
    rw [Real.sq_sqrt hS_pos.le] at hsq; linarith
  have hsqrtn_gt : 10000 < Real.sqrt (n : ℝ) := hS_gt.trans_le (min_le_left _ _)
  have hn_gt : 10000 ^ 2 < n := by
    have hsq : (10000 : ℝ) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_pos (by norm_num), abs_of_pos (Real.sqrt_pos.mpr hn_pos)]; exact hsqrtn_gt)
    rw [Real.sq_sqrt hn_pos.le] at hsq; exact_mod_cast hsq
  have hn'_ge : 2 ≤ n' := Nat.le_sqrt.mpr (by omega)
  have hsqrtn_le : Real.sqrt (n : ℝ) ≤ 2 * (n' : ℝ) := by
    have hlt_r : (n : ℝ) ≤ ((n' : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ ((n' : ℝ) + 1) * ((n' : ℝ) + 1) :=
        by exact_mod_cast (Nat.lt_succ_sqrt n).le
      linarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n' : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n' : ℝ) + 1)]
      exact Real.sqrt_le_sqrt hlt_r
    have : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (by omega : 1 ≤ n')
    linarith
  have hS_le : min (Real.sqrt (n : ℝ)) (d : ℝ) ≤ 2 * (min n' d : ℝ) := by
    rcases le_total (n' : ℝ) (d : ℝ) with hnd | hdn
    · rw [min_eq_left hnd]; exact (min_le_left _ _).trans hsqrtn_le
    · rw [min_eq_right hdn]; exact (min_le_right _ _).trans (by linarith)
  have hpow_lt : (n : ℝ) ^ η < ε * Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) :=
    (div_lt_iff₀ hsqrtS_pos).mp hε_lo
  have hpow2_lt : (n : ℝ) ^ (2 * η) ≤ ε ^ 2 * min (Real.sqrt (n : ℝ)) (d : ℝ) := by
    have hsq : ((n : ℝ) ^ η) ^ 2 ≤ (ε * Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ))) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_pos (zero_lt_one.trans_le hpow_one), abs_of_pos (mul_pos hε_pos hsqrtS_pos)]
        exact hpow_lt.le)
    have hrpow : ((n : ℝ) ^ η) ^ 2 = (n : ℝ) ^ (2 * η) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ η) 2, ← Real.rpow_mul hn_pos.le]; ring_nf
    rwa [hrpow, mul_pow, Real.sq_sqrt hS_pos.le] at hsq
  have h8pow : 8 * (n : ℝ) ^ (2 * η) ≤ (4 * ε) ^ 2 * (min n' d : ℝ) := by
    calc 8 * (n : ℝ) ^ (2 * η)
        ≤ 8 * (ε ^ 2 * min (Real.sqrt (n : ℝ)) (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow2_lt (by norm_num)
      _ ≤ 8 * (ε ^ 2 * (2 * (min n' d : ℝ))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS_le (sq_nonneg ε)) (by norm_num)
      _ = (4 * ε) ^ 2 * (min n' d : ℝ) := by ring
  have hpow2_one : (1 : ℝ) ≤ (n : ℝ) ^ (2 * η) := Real.one_le_rpow hn_one (by positivity)
  have h2_le : 2 ≤ (4 * ε) ^ 2 * (min n' d : ℝ) := by linarith
  have hlog_le : 2 * η * Real.log (n : ℝ) ≤ Real.log ((4 * ε) ^ 2 * (min n' d : ℝ)) := by
    rw [← Real.log_rpow hn_pos (2 * η)]
    exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (by linarith)
  have hinv_sq : ε⁻¹ ^ 2 ≤ (n : ℝ) := by
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hsq := Real.sq_sqrt hn_pos.le
      have hnn := Real.sqrt_nonneg (n : ℝ)
      nlinarith
    have h1 : 1 / Real.sqrt (n : ℝ) ≤ ε :=
      (one_div_le_one_div_of_le hsqrtS_pos
        (Real.sqrt_le_sqrt ((min_le_left _ _).trans hsqrt_le_n))).trans
        ((div_le_div_of_nonneg_right hpow_one hsqrtS_pos.le).trans hε_lo.le)
    have h2 : ε⁻¹ ≤ Real.sqrt (n : ℝ) := by
      simpa using one_div_le_one_div_of_le (div_pos one_pos (Real.sqrt_pos.mpr hn_pos)) h1
    have hsq : ε⁻¹ ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_pos (inv_pos.mpr hε_pos), abs_of_pos (Real.sqrt_pos.mpr hn_pos)]; exact h2)
    rwa [Real.sq_sqrt hn_pos.le] at hsq
  exact ⟨hn'_ge, hε_pos, h4ε, h8pow, h2_le, hlog_le, hinv_sq⟩

private lemma bounded_regime_lhs_le {η : ℝ} (hη : 0 < η) {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {ε : ℝ} (hε_lo : (n : ℝ) ^ η / Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) < ε)
    (hε_hi : ε < 1 / 100)
    (hsmall :
      ¬ ((Real.log (Nat.sqrt n : ℝ)) ^ ((51 : ℝ) / 50) ≤
          (4 * ε) ^ 2 * (min (Nat.sqrt n) d : ℝ) ∧
        Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 *
          Real.log ((Nat.sqrt n * (2 * Nat.sqrt n - 1) : ℕ) : ℝ)) ≤ d)) :
    ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤
      (max ((2 / η + 1) ^ 2) (217 / η)) ^ (2 / η) := by
  let n' := Nat.sqrt n
  obtain ⟨hn'2, hε_pos, _, h8pow, _, _, hinv_sq⟩ :=
    local_jl_param_estimates hη hn hd hε_lo hε_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_η : (n : ℝ) ^ η ≤ max ((2 / η + 1) ^ 2) (217 / η) := by
    rw [not_and_or] at hsmall
    rcases hsmall with hnotA | hnotB
    · push Not at hnotA
      have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
      have hlogn'_nonneg : 0 ≤ Real.log (n' : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n'))
      have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_one
      have hlog_le : Real.log (n' : ℝ) ≤ Real.log (n : ℝ) + 1 :=
        (Real.log_le_log (by positivity) hn'_le_n).trans (by linarith)
      have hrpow_le : (Real.log (n' : ℝ)) ^ ((51 : ℝ) / 50) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by
        calc (Real.log (n' : ℝ)) ^ ((51 : ℝ) / 50)
            ≤ (Real.log (n : ℝ) + 1) ^ ((51 : ℝ) / 50) :=
              Real.rpow_le_rpow hlogn'_nonneg hlog_le (by norm_num)
          _ ≤ (Real.log (n : ℝ) + 1) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (Real.log (n : ℝ) + 1) ^ 2 := Real.rpow_two _
      have hlog_rpow : Real.log (n : ℝ) ≤ (2 / η) * (n : ℝ) ^ (η / 2) := by
        calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) / (η / 2) :=
              log_le_rpow_div hn_pos (half_pos hη)
          _ = (2 / η) * (n : ℝ) ^ (η / 2) := by ring
      have hpow_half_one : (1 : ℝ) ≤ (n : ℝ) ^ (η / 2) :=
        Real.one_le_rpow hn_one (half_pos hη).le
      have hlog1 : Real.log (n : ℝ) + 1 ≤ (2 / η + 1) * (n : ℝ) ^ (η / 2) := by
        linarith [add_le_add hlog_rpow hpow_half_one]
      have hsq_rpow : ((n : ℝ) ^ (η / 2)) ^ 2 = (n : ℝ) ^ η := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (η / 2)) 2, ← Real.rpow_mul hn_pos.le]; ring_nf
      have hsq_bound : (Real.log (n : ℝ) + 1) ^ 2 ≤ (2 / η + 1) ^ 2 * (n : ℝ) ^ η := by
        nlinarith [mul_self_le_mul_self (by positivity) hlog1, hsq_rpow]
      have hpow2_eq : (n : ℝ) ^ (2 * η) = (n : ℝ) ^ η * (n : ℝ) ^ η := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      have hlt : (8 * (n : ℝ) ^ η) * (n : ℝ) ^ η < (2 / η + 1) ^ 2 * (n : ℝ) ^ η := by
        calc (8 * (n : ℝ) ^ η) * (n : ℝ) ^ η
            = 8 * (n : ℝ) ^ (2 * η) := by rw [mul_assoc, hpow2_eq]
          _ ≤ (4 * ε) ^ 2 * (min n' d : ℝ) := h8pow
          _ < (Real.log (n' : ℝ)) ^ ((51 : ℝ) / 50) := hnotA
          _ ≤ (Real.log (n : ℝ) + 1) ^ 2 := hrpow_le
          _ ≤ (2 / η + 1) ^ 2 * (n : ℝ) ^ η := hsq_bound
      have hpow_pos : 0 < (n : ℝ) ^ η := Real.rpow_pos_of_pos hn_pos η
      have h8le : 8 * (n : ℝ) ^ η ≤ (2 / η + 1) ^ 2 := le_of_mul_le_mul_right hlt.le hpow_pos
      exact (by linarith : (n : ℝ) ^ η ≤ (2 / η + 1) ^ 2).trans (le_max_left _ _)
    · push Not at hnotB
      have hd_lt : (d : ℝ) <
          12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ) + 1 := by
        have hpos : 0 < 12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ) := by
          have : 2 ≤ 2 * n' - 1 := by omega
          have : 1 < n' * (2 * n' - 1) := by nlinarith
          have : 0 < Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast this)
          have : 0 < (ε / (2 + ε))⁻¹ := inv_pos.mpr (div_pos hε_pos (by linarith))
          positivity
        have h1_r : (d : ℝ) + 1 ≤
            (Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 *
              Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ)) : ℝ) := by exact_mod_cast hnotB
        linarith [Nat.ceil_lt_add_one hpos.le]
      have hcard_le : n' * (2 * n' - 1) ≤ n ^ 2 := by
        have hsq : n' * n' ≤ n := Nat.sqrt_le n
        have : 2 * n' - 1 ≤ 2 * n' := Nat.sub_le _ _
        nlinarith
      have h2n'_ge : 2 ≤ 2 * n' - 1 := by omega
      have hlog_card : Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have hle_r : ((n' * (2 * n' - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hcard_le
        have hpos_card : (0 : ℝ) < ((n' * (2 * n' - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : 0 < n' * (2 * n' - 1))
        calc Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ)
            ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hpos_card hle_r
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      have heps_inv : (ε / (2 + ε))⁻¹ ^ 2 ≤ 9 * ε⁻¹ ^ 2 := by
        have h3 := (Metric.two_sided_eps_div_two_add_eps hε_pos (by linarith)).2.2.2
        have hpos1 : 0 ≤ (ε / (2 + ε))⁻¹ := inv_nonneg.mpr (div_nonneg hε_pos.le (by linarith))
        nlinarith [mul_self_le_mul_self hpos1 h3]
      have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := one_half_le_log_nat hn
      have h1_le_term : 1 ≤ ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
        have : (100 : ℝ) ≤ ε⁻¹ := by simpa using one_div_le_one_div_of_le hε_pos hε_hi.le
        have : (10000 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
        nlinarith
      have hd_le : (d : ℝ) ≤ 217 * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
        have hmul1 : 12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ) ≤
            216 * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
          calc 12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ)
              ≤ 12 * (9 * ε⁻¹ ^ 2) * (2 * Real.log (n : ℝ)) := by
                have hpos_l : 0 ≤ Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ n' * (2 * n' - 1)))
                exact mul_le_mul (by linarith) hlog_card hpos_l (by positivity)
            _ = 216 * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by ring
        linarith
      have hd_lower : (n : ℝ) ^ (2 * η) * ε⁻¹ ^ 2 ≤ (d : ℝ) := by
        have hS_pos : 0 < min (Real.sqrt (n : ℝ)) (d : ℝ) :=
          lt_min (Real.sqrt_pos.mpr hn_pos) (by positivity)
        have hdiv : (n : ℝ) ^ η / Real.sqrt (d : ℝ) ≤ ε :=
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le η) (Real.sqrt_pos.mpr hS_pos)
            (Real.sqrt_le_sqrt (min_le_right _ _))).trans hε_lo.le
        have hmul : (n : ℝ) ^ η * ε⁻¹ ≤ Real.sqrt (d : ℝ) := by
          rw [← div_eq_mul_inv, div_le_iff₀ hε_pos]
          linarith [(div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d))).mp hdiv]
        have hsq := mul_self_le_mul_self
          (mul_nonneg (Real.rpow_nonneg hn_pos.le η) (inv_nonneg.mpr hε_pos.le)) hmul
        have hrpow2 : (n : ℝ) ^ η * (n : ℝ) ^ η = (n : ℝ) ^ (2 * η) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ d)]
      have hpow2_le : (n : ℝ) ^ (2 * η) ≤ 217 * Real.log (n : ℝ) := by
        have hcomb : (n : ℝ) ^ (2 * η) * ε⁻¹ ^ 2 ≤ (217 * Real.log (n : ℝ)) * ε⁻¹ ^ 2 := by
          linarith
        exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos (inv_pos.mpr hε_pos))
      have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ η / η := log_le_rpow_div hn_pos hη
      have hpow2_eq : (n : ℝ) ^ (2 * η) = (n : ℝ) ^ η * (n : ℝ) ^ η := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      have hcomb2 : (n : ℝ) ^ η * (n : ℝ) ^ η ≤ (217 / η) * (n : ℝ) ^ η := by
        calc (n : ℝ) ^ η * (n : ℝ) ^ η
            = (n : ℝ) ^ (2 * η) := hpow2_eq.symm
          _ ≤ 217 * Real.log (n : ℝ) := hpow2_le
          _ ≤ 217 * ((n : ℝ) ^ η / η) := mul_le_mul_of_nonneg_left hlog_rpow (by norm_num)
          _ = (217 / η) * (n : ℝ) ^ η := by ring
      exact (le_of_mul_le_mul_right hcomb2 (Real.rpow_pos_of_pos hn_pos η)).trans
        (le_max_right _ _)
  have hn_le_M : (n : ℝ) ≤ (max ((2 / η + 1) ^ 2) (217 / η)) ^ (1 / η) := by
    have h1 : ((n : ℝ) ^ η) ^ (1 / η) ≤ (max ((2 / η + 1) ^ 2) (217 / η)) ^ (1 / η) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le η) hpow_η (by positivity)
    rwa [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hη.ne', Real.rpow_one] at h1
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  calc ε⁻¹ ^ 2 * Real.log (n : ℝ)
      ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hinv_sq hlog_le_n (Real.log_nonneg hn_one) hn_pos.le
    _ ≤ (max ((2 / η + 1) ^ 2) (217 / η)) ^ (1 / η) *
          (max ((2 / η + 1) ^ 2) (217 / η)) ^ (1 / η) :=
        mul_le_mul hn_le_M hn_le_M hn_pos.le (by positivity)
    _ = (max ((2 / η + 1) ^ 2) (217 / η)) ^ (2 / η) := by
        rw [← Real.rpow_add (by positivity)]; ring_nf

private lemma exists_compressed_graph_of_jl_map
    {Z₀ : Type*} [MetricSpace Z₀] [Fintype Z₀] [Nontrivial Z₀]
    (G₀ : SimpleGraph Z₀) [DecidableRel G₀.Adj] (hdeg₀ : ∀ u : Z₀, G₀.degree u ≤ 3)
    {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (φ : Z₀ → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ u v : Z₀, dist u v ≤ dist (φ u) (φ v) ∧ dist (φ u) (φ v) ≤ (1 + ε) * dist u v) :
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph Z)
      (_ : DecidableRel G.Adj),
      Z.card = Fintype.card Z₀ ∧
      Metric.aspectRatio Z ≤ (1 + ε) * Metric.aspectRatio Z₀ ∧
      (∀ v : Z, G.degree v ≤ 3) ∧
      ∀ ⦃m : ℕ⦄ (f : Z → EuclideanSpace ℝ (Fin m)),
        IsLocalEmbedding G (1 + ε) f →
        ∃ h : Z₀ → EuclideanSpace ℝ (Fin m), IsLocalEmbedding G₀ ((1 + ε) ^ 2) h := by
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    by_contra hne
    have hpos : 0 < dist u v := dist_pos.mpr hne
    have hlo := (hφ u v).1; rw [huv, dist_self] at hlo; linarith
  let Z : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image φ
  have hZ_card : Z.card = Fintype.card Z₀ := by
    dsimp [Z]; rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
  let eφ : Z₀ ≃ Z :=
    Equiv.ofBijective
      (fun u ↦ ⟨φ u, Finset.mem_image_of_mem φ (Finset.mem_univ u)⟩)
      ⟨fun u v h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩
  have _ : Nontrivial Z := eφ.symm.nontrivial
  let G : SimpleGraph Z := equivSimpleGraph eφ G₀
  have hZ_ar : Metric.aspectRatio Z ≤ (1 + ε) * Metric.aspectRatio Z₀ := by
    have hbound :=
      Metric.aspectRatio_le_of_bounds (X := Z)
        (m := Metric.minPairDist Z₀) (M := (1 + ε) * Metric.maxPairDist Z₀)
        (Metric.minPairDist_pos (X := Z₀))
        (fun x y hxy ↦ by
          have huv : eφ.symm x ≠ eφ.symm y := eφ.symm.injective.ne hxy
          have h1 := Metric.minPairDist_le_dist huv
          have h2 := (hφ (eφ.symm x) (eφ.symm y)).1
          have hx : φ (eφ.symm x) = x.val := congrArg Subtype.val (eφ.apply_symm_apply x)
          have hy : φ (eφ.symm y) = y.val := congrArg Subtype.val (eφ.apply_symm_apply y)
          rw [hx, hy] at h2; exact h1.trans h2)
        (fun x y _ ↦ by
          have h1 := (hφ (eφ.symm x) (eφ.symm y)).2
          have h2 := Metric.dist_le_maxPairDist (eφ.symm x) (eφ.symm y)
          have hx : φ (eφ.symm x) = x.val := congrArg Subtype.val (eφ.apply_symm_apply x)
          have hy : φ (eφ.symm y) = y.val := congrArg Subtype.val (eφ.apply_symm_apply y)
          rw [hx, hy] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith)))
    rwa [mul_div_assoc, ← Metric.aspectRatio_def] at hbound
  refine ⟨Z, G, inferInstance, hZ_card, hZ_ar, fun v ↦ ?_, fun m f hf ↦ ?_⟩
  · rw [degree_equivSimpleGraph]; exact hdeg₀ (eφ.symm v)
  · obtain ⟨_, r, hr, hedge⟩ := isLocalEmbedding_iff.mp hf
    refine ⟨fun u ↦ f (eφ u), isLocalEmbedding_iff.mpr ⟨by nlinarith, r, hr, fun u v hadj ↦ ?_⟩⟩
    have hadjG : G.Adj (eφ u) (eφ v) := (equivSimpleGraph_adj_apply eφ G₀ u v).mpr hadj
    obtain ⟨hlo_f, hhi_f⟩ := hedge hadjG
    obtain ⟨hlo_φ, hhi_φ⟩ := hφ u v
    have hdist_eφ : dist (eφ u) (eφ v) = dist (φ u) (φ v) := rfl
    rw [hdist_eφ] at hlo_f hhi_f
    refine ⟨(mul_le_mul_of_nonneg_left hlo_φ hr.le).trans hlo_f, hhi_f.trans ?_⟩
    calc (1 + ε) * r * dist (φ u) (φ v)
        ≤ (1 + ε) * r * ((1 + ε) * dist u v) :=
          mul_le_mul_of_nonneg_left hhi_φ (mul_nonneg (by linarith) hr.le)
      _ = (1 + ε) ^ 2 * r * dist u v := by ring

private lemma exists_two_point_local_jl_fallback
    {d : ℕ} (hd : 1 ≤ d) {M_card M_ar B : ℝ} (hcard : 2 ≤ M_card) (har : 1 ≤ M_ar)
    (hB : B ≤ 1) :
    ∃ (Z : Finset (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph Z)
      (_ : DecidableRel G.Adj),
      (Z.card : ℝ) ≤ M_card ∧
      Metric.aspectRatio Z ≤ M_ar ∧
      (∀ v : Z, G.degree v ≤ 3) ∧
      ∀ ⦃m : ℕ⦄ (f : Z → EuclideanSpace ℝ (Fin m)) ⦃D' : ℝ⦄,
        IsLocalEmbedding G D' f → B ≤ (m : ℝ) := by
  let p₀ : EuclideanSpace ℝ (Fin d) := 0
  let p₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hnorm₁ : ‖p₁‖ = 1 := by simp [p₁, PiLp.norm_single]
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have : ‖p₀‖ = ‖p₁‖ := congrArg Norm.norm h
    simp [p₀, hnorm₁] at this
  have hdist01 : dist p₀ p₁ = 1 := by
    rw [dist_eq_norm, show p₀ - p₁ = -p₁ by simp [p₀], norm_neg, hnorm₁]
  let Z : Finset (EuclideanSpace ℝ (Fin d)) := {p₀, p₁}
  have hZ_card : Z.card = 2 := Finset.card_pair hp01
  let x₀ : Z := ⟨p₀, by simp [Z]⟩
  let x₁ : Z := ⟨p₁, by simp [Z]⟩
  have hx01 : x₀ ≠ x₁ := fun h ↦ hp01 (congrArg Subtype.val h)
  have _ : Nontrivial Z := ⟨⟨x₀, x₁, hx01⟩⟩
  have hZ_dist_one : ∀ x y : Z, x ≠ y → dist x y = 1 := fun x y hxy ↦ by
    have hx : x.val = p₀ ∨ x.val = p₁ := by
      simpa only [Z, Finset.mem_insert, Finset.mem_singleton] using x.property
    have hy : y.val = p₀ ∨ y.val = p₁ := by
      simpa only [Z, Finset.mem_insert, Finset.mem_singleton] using y.property
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact False.elim (hxy (Subtype.ext (hx0.trans hy0.symm)))
    · change dist x.val y.val = 1; rw [hx0, hy1, hdist01]
    · change dist x.val y.val = 1; rw [hx1, hy0, dist_comm, hdist01]
    · exact False.elim (hxy (Subtype.ext (hx1.trans hy1.symm)))
  have hZ_ar : Metric.aspectRatio Z ≤ M_ar := by
    linarith [Metric.aspectRatio_le_of_bounds zero_lt_one
      (fun x y hxy ↦ (hZ_dist_one x y hxy).ge) (fun x y hxy ↦ (hZ_dist_one x y hxy).le)]
  refine ⟨Z, (⊤ : SimpleGraph Z), inferInstance, ?_, hZ_ar, fun v ↦ ?_, fun m f D' hf ↦ ?_⟩
  · rw [hZ_card]; exact_mod_cast hcard
  · have hlt : (⊤ : SimpleGraph Z).degree v < Fintype.card Z := SimpleGraph.degree_lt_card_verts _
    rw [Fintype.card_coe, hZ_card] at hlt; omega
  · obtain ⟨_, r, hr, hedge⟩ := isLocalEmbedding_iff.mp hf
    have hlo := (hedge (hx01 : (⊤ : SimpleGraph Z).Adj x₀ x₁)).1
    rw [hZ_dist_one x₀ x₁ hx01, mul_one] at hlo
    have hm_pos : 1 ≤ m := by
      by_contra hm0; have hm_eq : m = 0 := by omega
      subst hm_eq; have hfeq : f x₀ = f x₁ := Subsingleton.elim _ _
      rw [hfeq, dist_self] at hlo; linarith
    exact hB.trans (by exact_mod_cast hm_pos)

/-- Scale-invariant dimension lower bound for degree-`3` graphically local Euclidean flattening:
there exist universal positive constants `C_card > 0` and `C_ar > 0` such that for any fixed
`η > 0`, there exists `c_η > 0` such that for all integers `n, d ≥ 2` and any
`ε ∈ (n ^ η / √(min(√n, d)), 1 / 100)`, there exists a finite subset
`Z ⊆ EuclideanSpace ℝ (Fin d)` and a graph `G : SimpleGraph Z` of maximum degree at most `3`
with `(Z.card : ℝ) ≤ C_card * n` and `Metric.aspectRatio Z ≤ C_ar * Real.log n * ε⁻¹ ^ 2` such
that every `G`-local `(1 + ε)`-embedding `f : Z → EuclideanSpace ℝ (Fin m)` forces
`c_η * ε⁻¹ ^ 2 * Real.log n ≤ m`. -/
theorem exists_degree_three_isLocalEmbedding_jl_dimension_lower_bound :
    ∃ (C_card C_ar : ℝ), 0 < C_card ∧ 0 < C_ar ∧
      ∀ ⦃η : ℝ⦄, 0 < η →
        ∃ c_η : ℝ, 0 < c_η ∧
          ∀ ⦃n d : ℕ⦄, 2 ≤ n → 2 ≤ d →
            ∀ ⦃ε : ℝ⦄, (n : ℝ) ^ η / Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) < ε →
              ε < 1 / 100 →
                ∃ (Z : Finset (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph Z)
                  (_ : DecidableRel G.Adj),
                  (Z.card : ℝ) ≤ C_card * (n : ℝ) ∧
                  Metric.aspectRatio Z ≤ C_ar * Real.log (n : ℝ) * ε⁻¹ ^ 2 ∧
                  (∀ v : Z, G.degree v ≤ 3) ∧
                  ∀ ⦃m : ℕ⦄ (f : Z → EuclideanSpace ℝ (Fin m)),
                    IsLocalEmbedding G (1 + ε) f →
                    c_η * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤ (m : ℝ) := by
  obtain ⟨c₀, hc₀, hLN⟩ := Metric.larsen_nelson_jl_lower_bound
  refine ⟨2, 2048, by norm_num, by norm_num, fun {η} hη ↦ ?_⟩
  obtain ⟨B_η, hB_def⟩ : ∃ B : ℝ, B = (max ((2 / η + 1) ^ 2) (217 / η)) ^ (2 / η) := ⟨_, rfl⟩
  have hB_pos : 0 < B_η := by rw [hB_def]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨c_η, hc_def⟩ : ∃ c : ℝ, c = min (c₀ * η / 8) (1 / (B_η + 1)) := ⟨_, rfl⟩
  have hc_η_pos : 0 < c_η := by rw [hc_def]; exact lt_min (by positivity) (by positivity)
  have hc_le_left : c_η ≤ c₀ * η / 8 := by rw [hc_def]; exact min_le_left _ _
  have hc_le_right : c_η ≤ 1 / (B_η + 1) := by rw [hc_def]; exact min_le_right _ _
  refine ⟨c_η, hc_η_pos, fun {n d} hn hd {ε} hε_lo hε_hi ↦ ?_⟩
  let n' := Nat.sqrt n
  obtain ⟨hn'2, hε_pos, h4ε_lt, _, h2_le_min, hlog_min, _⟩ :=
    local_jl_param_estimates hη hn hd hε_lo hε_hi
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := one_half_le_log_nat hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  by_cases hlarge :
      (Real.log (n' : ℝ)) ^ ((51 : ℝ) / 50) ≤ (4 * ε) ^ 2 * (min n' d : ℝ) ∧
      Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log ((n' * (2 * n' - 1) : ℕ) : ℝ)) ≤ d
  · obtain ⟨hlargeA, hlargeB⟩ := hlarge
    obtain ⟨X, hX_card, hX_ar, hX_lb⟩ :=
      hLN hn'2 hd (by linarith : 0 < 4 * ε) h4ε_lt h2_le_min hlargeA
    have _ : Nontrivial X := by
      rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe, hX_card]; omega
    let ιX : X → EuclideanSpace ℝ (Fin d) := Subtype.val
    have hιX : Isometry ιX := isometry_subtype_coe
    let D : ℝ := 1 + 4 * ε
    have hD : 1 ≤ D := by dsimp [D]; linarith
    have hα : 0 < reductionStep X D ε := reductionStep_pos (zero_lt_one.trans_le hD) hε_pos
    have hα_min : 2 * reductionStep X D ε ≤ Metric.minPairDist X :=
      two_mul_reductionStep_le_minPairDist hD (by linarith)
    let _ : MetricSpace (ReductionVertex X) := lpMetricSpace 2 hα hα_min hιX
    let ιZ₀ : ReductionVertex X → EuclideanSpace ℝ (Fin (d + (2 * Fintype.card X - 1))) :=
      l2Embed (reductionStep X D ε) ιX
    have hιZ₀ : Isometry ιZ₀ := isometry_lpEmbed 2 hα hα_min hιX
    have hcardZ₀ : Fintype.card (ReductionVertex X) = n' * (2 * n' - 1) := by
      rw [card_reductionVertex, Fintype.card_coe, hX_card]
    have hcardZ₀_le : Fintype.card (ReductionVertex X) ≤ 2 * n := by
      rw [hcardZ₀]; nlinarith only [Nat.sqrt_le n, Nat.sub_le (2 * n') 1]
    have hlargeB' :
        Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 *
          Real.log (Fintype.card (ReductionVertex X))) ≤ d := by rwa [hcardZ₀]
    obtain ⟨φ, hφ_dist, _⟩ :=
      Metric.exists_jl_isBiLipschitzDistortion_of_le ιZ₀ hε_pos (by linarith only [hε_hi]) hlargeB'
    have hφ_bounds : ∀ u v : ReductionVertex X,
        dist u v ≤ dist (φ u) (φ v) ∧ dist (φ u) (φ v) ≤ (1 + ε) * dist u v := fun u v ↦ by
      obtain ⟨hlo, hhi⟩ := hφ_dist u v
      rw [hιZ₀.dist_eq u v] at hlo hhi; exact ⟨hlo, hhi⟩
    have hZ₀_ar : Metric.aspectRatio (ReductionVertex X) ≤ 1536 * Real.log (n : ℝ) * ε⁻¹ ^ 2 := by
      have har₁ := (aspectRatio_lp_reductionStep_le 2 hD hε_pos (by linarith only [hε_hi]) hιX).2
      have hX_ar' : Metric.aspectRatio X ≤ 4 * ε⁻¹ := by
        calc Metric.aspectRatio X ≤ 16 * (4 * ε)⁻¹ := hX_ar
          _ = 4 * ε⁻¹ := by ring
      have hD_sq : D ^ 2 ≤ 2 := by dsimp [D]; nlinarith only [hε_pos, hε_hi]
      have hlog_n' : Real.log (Fintype.card X : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by
        rw [Fintype.card_coe, hX_card]
        have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
        linarith only [Real.log_le_log (by positivity) hn'_le_n, hlogn_ge]
      have hnum : 64 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X : ℝ) + 1) ≤
          64 * (4 * ε⁻¹) * 2 * (3 * Real.log (n : ℝ)) := by
        have hL_nonneg : 0 ≤ Real.log (Fintype.card X : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by
            rw [Fintype.card_coe, hX_card]; exact_mod_cast (by omega : 1 ≤ n')
          linarith only [Real.log_nonneg this]
        have h2 : 64 * Metric.aspectRatio X * D ^ 2 ≤ 64 * (4 * ε⁻¹) * 2 :=
          mul_le_mul (by linarith only [hX_ar']) hD_sq (sq_nonneg D) (by positivity)
        exact mul_le_mul h2 hlog_n' hL_nonneg (by positivity)
      calc Metric.aspectRatio (ReductionVertex X)
          ≤ 64 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X : ℝ) + 1) / ε := har₁
        _ ≤ (64 * (4 * ε⁻¹) * 2 * (3 * Real.log (n : ℝ))) / ε :=
            div_le_div_of_nonneg_right hnum hε_pos.le
        _ = 1536 * Real.log (n : ℝ) * ε⁻¹ ^ 2 := by rw [div_eq_mul_inv]; ring
    obtain ⟨Z, G, instG, hZ_card, hZ_ar₀, hG_deg, hZ_pull⟩ :=
      exists_compressed_graph_of_jl_map (reductionGraph X) degree_reductionGraph_le_three
        hε_pos.le φ hφ_bounds
    have hZ_ar : Metric.aspectRatio Z ≤ 2048 * Real.log (n : ℝ) * ε⁻¹ ^ 2 := by
      calc Metric.aspectRatio Z
          ≤ (1 + ε) * Metric.aspectRatio (ReductionVertex X) := hZ_ar₀
        _ ≤ (1 + 1 / 100) * (1536 * Real.log (n : ℝ) * ε⁻¹ ^ 2) :=
            mul_le_mul (by linarith only [hε_hi]) hZ₀_ar Metric.aspectRatio_nonneg (by norm_num)
        _ ≤ 2048 * Real.log (n : ℝ) * ε⁻¹ ^ 2 := by
            have hnn : 0 ≤ Real.log (n : ℝ) * ε⁻¹ ^ 2 := by positivity
            linarith only [hnn]
    refine ⟨Z, G, instG, ?_, hZ_ar, hG_deg, fun m f hf ↦ ?_⟩
    · rw [hZ_card]; exact_mod_cast hcardZ₀_le
    · obtain ⟨h, hloc⟩ := hZ_pull f hf
      by_contra hlt_m; push Not at hlt_m
      have hX_no_embed : ∀ (g : X → EuclideanSpace ℝ (Fin m)) (D₀ : ℝ),
          Metric.IsBiLipschitzDistortion D₀ g → D ≤ D₀ := fun g D₀ hg ↦ by
        by_contra hD₀_lt; push Not at hD₀_lt
        have hm_ge := hX_lb g (hg.mono hD₀_lt.le)
        have hm_ge' : (c₀ * η / 8) * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤ (m : ℝ) := by
          have hinv4 : (4 * ε)⁻¹ ^ 2 = (1 / 16) * ε⁻¹ ^ 2 := by rw [mul_inv, mul_pow]; ring
          calc (c₀ * η / 8) * ε⁻¹ ^ 2 * Real.log (n : ℝ)
              = c₀ * ((1 / 16) * ε⁻¹ ^ 2) * (2 * η * Real.log (n : ℝ)) := by ring
            _ ≤ c₀ * (4 * ε)⁻¹ ^ 2 * Real.log ((4 * ε) ^ 2 * (min n' d : ℝ)) := by
                rw [hinv4]; exact mul_le_mul_of_nonneg_left hlog_min (by positivity)
            _ ≤ (m : ℝ) := hm_ge
        have hc_mul : c_η * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤
            (c₀ * η / 8) * ε⁻¹ ^ 2 * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_le_left (sq_nonneg _)) hlogn_pos.le
        linarith only [hlt_m, hm_ge', hc_mul]
      have htree_le : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
          dist u v ≤ reductionStep X D ε := fun u v htree ↦ by
        rw [← hιZ₀.dist_eq u v]; exact dist_lpEmbed_treeAdj_le 2 hα.le ιX htree
      have hleaf_eq : ∀ (x y : X) (j : Fin (Fintype.card X)),
          dist (leafVertex x j) (leafVertex y j) = dist x y := fun x y j ↦ by
        rw [← hιZ₀.dist_eq (leafVertex x j) (leafVertex y j)]
        exact dist_lpEmbed_leafVertex 2 (reductionStep X D ε) hιX x y j
      have hD_sub : D - ε ≤ (1 + ε) ^ 2 :=
        sub_le_of_isLocalEmbedding_reductionGraph hD hε_pos (by linarith only [hD, hε_hi])
          htree_le hleaf_eq hX_no_embed hloc
      dsimp [D] at hD_sub; nlinarith only [hD_sub, hε_pos, hε_hi]
  · have hbounded : ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤ B_η := by
      rw [hB_def]; exact bounded_regime_lhs_le hη hn hd hε_lo hε_hi hlarge
    have hcard2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn2]
    have har2 : (1 : ℝ) ≤ 2048 * Real.log (n : ℝ) * ε⁻¹ ^ 2 := by
      have heps_inv : (100 : ℝ) ≤ ε⁻¹ := by simpa using one_div_le_one_div_of_le hε_pos hε_hi.le
      nlinarith only [heps_inv, hlogn_ge]
    have hB1 : c_η * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤ 1 := by
      calc c_η * ε⁻¹ ^ 2 * Real.log (n : ℝ)
          = c_η * (ε⁻¹ ^ 2 * Real.log (n : ℝ)) := mul_assoc _ _ _
        _ ≤ (1 / (B_η + 1)) * B_η :=
            mul_le_mul hc_le_right hbounded (by positivity) (by positivity)
        _ ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by linarith only [hB_pos])]
            linarith only [hB_pos]
    obtain ⟨Z, G, instG, hZ_card, hZ_ar, hG_deg, hZ_lb⟩ :=
      exists_two_point_local_jl_fallback (by omega : 1 ≤ d) hcard2 har2 hB1
    exact ⟨Z, G, instG, hZ_card, hZ_ar, hG_deg, fun m f hf ↦ hZ_lb f hf⟩

/-- Dimension lower bound for non-contracting degree-`3` graphically local Euclidean flattening:
there exist universal positive constants `C_card > 0` and `C_ar > 0` such that for any fixed
`η > 0`, there exists `c_η > 0` such that for all integers `n, d ≥ 2` and any
`ε ∈ (n ^ η / √(min(√n, d)), 1 / 100)`, there exists a finite subset
`Z ⊆ EuclideanSpace ℝ (Fin d)` and a graph `G : SimpleGraph Z` of maximum degree at most `3`
with `(Z.card : ℝ) ≤ C_card * n` and `Metric.aspectRatio Z ≤ C_ar * Real.log n * ε⁻¹ ^ 2` such
that every map `f : Z → EuclideanSpace ℝ (Fin m)` satisfying
`dist x y ≤ dist (f x) (f y) ≤ (1 + ε) * dist x y` along all edges `G.Adj x y` forces
`c_η * ε⁻¹ ^ 2 * Real.log n ≤ m`. -/
theorem exists_degree_three_local_jl_dimension_lower_bound :
    ∃ (C_card C_ar : ℝ), 0 < C_card ∧ 0 < C_ar ∧
      ∀ ⦃η : ℝ⦄, 0 < η →
        ∃ c_η : ℝ, 0 < c_η ∧
          ∀ ⦃n d : ℕ⦄, 2 ≤ n → 2 ≤ d →
            ∀ ⦃ε : ℝ⦄, (n : ℝ) ^ η / Real.sqrt (min (Real.sqrt (n : ℝ)) (d : ℝ)) < ε →
              ε < 1 / 100 →
                ∃ (Z : Finset (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph Z)
                  (_ : DecidableRel G.Adj),
                  (Z.card : ℝ) ≤ C_card * (n : ℝ) ∧
                  Metric.aspectRatio Z ≤ C_ar * Real.log (n : ℝ) * ε⁻¹ ^ 2 ∧
                  (∀ v : Z, G.degree v ≤ 3) ∧
                  ∀ ⦃m : ℕ⦄ (f : Z → EuclideanSpace ℝ (Fin m)),
                    (∀ ⦃x y : Z⦄, G.Adj x y →
                      dist x y ≤ dist (f x) (f y) ∧
                      dist (f x) (f y) ≤ (1 + ε) * dist x y) →
                    c_η * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤ (m : ℝ) := by
  obtain ⟨C_card, C_ar, hCc, hCa, hη_all⟩ :=
    exists_degree_three_isLocalEmbedding_jl_dimension_lower_bound
  refine ⟨C_card, C_ar, hCc, hCa, fun {η} hη ↦ ?_⟩
  obtain ⟨c_η, hc, hmain⟩ := hη_all hη
  refine ⟨c_η, hc, fun {n d} hn hd {ε} hε_lo hε_hi ↦ ?_⟩
  have hε_pos : 0 < ε := (local_jl_param_estimates hη hn hd hε_lo hε_hi).2.1
  obtain ⟨Z, G, instG, hZ_card, hZ_ar, hG_deg, hZ_lb⟩ := hmain hn hd hε_lo hε_hi
  refine ⟨Z, G, instG, hZ_card, hZ_ar, hG_deg, fun m f hf ↦ hZ_lb f ?_⟩
  exact isLocalEmbedding_iff.mpr ⟨by linarith, 1, zero_lt_one, fun x y hadj ↦ by
    simpa using hf hadj⟩

end LocalJLDimensionLowerBound

end Papers.arxiv_2608_15779

end
