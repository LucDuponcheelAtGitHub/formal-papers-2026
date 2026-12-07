module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_19799.PathLifting
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Expected Path Magnitudes and Layered Fully-Connected ReLU Networks

This module formalizes the diagonal entries of the path-magnitude matrix $G = \partial\Phi^\top
\partial\Phi$ and their expectations under independent random parameter initialization on a genuine
probability space, builds a centered Rademacher product measure from
`TauCeti.Probability.rademacherMeasure`, and specializes the DAG path-lifting theory to layered
fully-connected ReLU networks (LFCNs) from Arthur Lebeurrier, Titouan Vayer, and Rémi Gribonval,
*Path-conditioned training: a principled way to rescale ReLU neural networks*
(`arXiv:2602.19799v2`), proved under standard Lean axioms.

## Main declarations

- **DAG path-magnitude diagonal & expectation**: `dag_gramDiag_eq`, `dag_expected_gramDiag_eq`.
- **Centered Rademacher product probability witness**: `rademacherProdMeasure`,
  `rademacherInitParams`, `measurable_rademacherInitParams`, `iIndepFun_rademacherInitParams`,
  `integrable_sq_rademacherInitParams`, `integral_rademacherInitParams_eq_zero`,
  `integral_sq_rademacherInitParams`.
- **Concrete LFCN digraph, path bijection, & path counts**: `LfcnVertex`, `lfcnDigraph`,
  `isAcyclic_lfcnDigraph`, `mem_inNeurons_lfcnDigraph`, `mem_outNeurons_lfcnDigraph`,
  `mem_hiddenNeurons_lfcnDigraph`, `lfcnOutputPathEquiv`, `lfcn_input_edge_path_count`,
  `lfcn_bias_edge_path_count`, `lfcn_bias_path_count`.
- **Closed-form expected path magnitudes & standard initialization**: `lfcnEdgeLayer`,
  `lfcnBiasLayer`, `lfcnParamLayer`, `lfcnLayerScale`, `lfcn_expected_gramDiag_bias`,
  `lfcn_expected_gramDiag_edge`, `lfcn_expected_gramDiag_ak_bias`,
  `lfcn_expected_gramDiag_ak_edge`, `lfcn_expected_standard_init_bias`,
  `lfcn_expected_standard_init_edge`.
- **Errata counterexamples**: `counterexample_lfcn_bias_path_count_and_expected_general`,
  `counterexample_lfcn_expected_ak_edge`.

## Source correspondence

- `new_file.tex`:
  - `eq:path-magnitude`, `eq:expected-gi` (lines 1886–1898): `dag_gramDiag_eq`,
    `dag_expected_gramDiag_eq`, `rademacherProdMeasure`, `rademacherInitParams`.
  - `app:LFCN` (lines 1900–1943): `LfcnVertex`, `lfcnDigraph`, `isAcyclic_lfcnDigraph`,
    `lfcnOutputPathEquiv`, `lfcn_input_edge_path_count`, `lfcn_bias_edge_path_count`,
    `lfcn_bias_path_count`.
  - `eq:expected-general`, `eq:expected-ak` (lines 1948–1976): `lfcn_expected_gramDiag_bias`,
    `lfcn_expected_gramDiag_edge`, `lfcn_expected_gramDiag_ak_bias`,
    `lfcn_expected_gramDiag_ak_edge`.
  - `prop:expected-standard-init-main`, `prop:expected-standard-init`, `eq:expected-kaiming`
    (lines 829–837, 1987–2002): `lfcn_expected_standard_init_bias`,
    `lfcn_expected_standard_init_edge`.

## Formalization Notes

- In `app:LFCN` line 1937 and `eq:expected-general` line 1953, a bias parameter $b$ in layer
  $k \in \{0, \ldots, L - 2\}$ sits at a fixed hidden neuron in neuron-layer $k + 1$, so the path
  count starts at $i = k + 2$ (`\prod_{i=k+2}^L n_i`) rather than $i = k + 1$
  (`lfcn_bias_path_count`, `lfcn_expected_gramDiag_bias`; matching lines 1969 and 1995), verified
  by `counterexample_lfcn_bias_path_count_and_expected_general`.
- In `eq:expected-ak` line 1973, factoring $n_L \sigma_{k+1}^2$ in the edge branch requires
  $k + 1 < L$ and excludes both $j \neq k$ and $j \neq k + 1$ from the bias-sum product
  (`\prod_{j=i+1, j \neq k, k+1}^{L-1} a_j`, `lfcn_expected_gramDiag_ak_edge`; lines 835 and 1998
  remain exact for all $k \in \{0, \ldots, L - 1\}$), verified by
  `counterexample_lfcn_expected_ak_edge`.
-/

public section

namespace Papers.arxiv_2602_19799

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### 1. Expected Path Magnitudes on DAGs and Centered Rademacher Initialization -/

section DagExpectedMagnitude

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Deterministic path-magnitude diagonal entry of `(pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ`
at parameter `i`, expressed as a sum over output paths containing `i`. -/
theorem dag_gramDiag_eq (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (i : DagParam G) :
    let _ := fintypeOutputPath G hG
    ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i =
      ∑ p ∈ Finset.univ.filter (fun p : OutputPath G ↦ i ∈ p.paramFinset G),
        ∏ j ∈ (p.paramFinset G).erase i, (θ j) ^ 2 := by
  intro _; rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.transpose_apply, congrFun (congrFun (pathLiftJacobian_def G θ) p) i]
  split_ifs
  · rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ (sq (θ j)).symm
  · exact mul_zero 0

private theorem integrable_finset_prod_of_iIndepFun {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    (hf_indep : iIndepFun f μ) (s : Finset ι) (hf_int : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∏ j ∈ s, f j ω) μ := by
  classical
  let g : ι → Ω → ℝ := fun j ↦
    if hj : j ∈ s then (hf_int j hj).aemeasurable.mk (f j) else fun _ ↦ 0
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ by
    dsimp only [g]; split_ifs with hj
    · exact (hf_int j hj).aemeasurable.measurable_mk
    · exact measurable_const
  have hg_ae : ∀ j ∈ s, f j =ᵐ[μ] g j := fun j hj ↦ by
    dsimp only [g]; simp only [hj, ↓reduceDIte]; exact (hf_int j hj).aemeasurable.ae_eq_mk
  have hg_indep : iIndepFun g μ := by
    refine (hf_indep.comp (fun j (x : ℝ) ↦ if j ∈ s then x else 0) fun j ↦ by
      split_ifs <;> [exact measurable_id; exact measurable_const]).congr fun j ↦ ?_
    dsimp only [Function.comp_def, g]
    by_cases hj : j ∈ s <;> simp only [hj, ↓reduceIte, ↓reduceDIte]
    · exact (hf_int j hj).aemeasurable.ae_eq_mk
    · rfl
  have hg_int_s : ∀ t : Finset ι, t ⊆ s → Integrable (fun ω ↦ ∏ j ∈ t, g j ω) μ := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simpa only [Finset.prod_empty] using integrable_const (1 : ℝ)
    | insert a t hat ih =>
      intro hsub; have ha_s := hsub (Finset.mem_insert_self a t)
      have hind_mul : IndepFun (g a) (fun ω ↦ ∏ j ∈ t, g j ω) μ :=
        ((hg_indep.indepFun_finset {a} t (Finset.disjoint_singleton_left.mpr hat) hg_meas).comp
          (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι)))
          (Finset.measurable_prod Finset.univ fun (j : t) _ ↦ measurable_pi_apply j)).congr .rfl
          (Filter.Eventually.of_forall fun ω ↦ Finset.prod_coe_sort t (fun j ↦ g j ω))
      exact (hind_mul.integrable_mul ((hf_int a ha_s).congr (hg_ae a ha_s))
        (ih (Finset.Subset.trans (Finset.subset_insert a t) hsub))).congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.prod_insert hat])
  refine (hg_int_s s Subset.rfl).congr ?_
  filter_upwards [(Filter.eventually_all_finset s).mpr fun j hj ↦ (hg_ae j hj).symm] with ω hω
  exact Finset.prod_congr rfl fun j hj ↦ hω j hj

private theorem integral_finset_prod_of_iIndepFun {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf_indep : iIndepFun f μ) (s : Finset ι)
    (hf_meas : ∀ j ∈ s, AEStronglyMeasurable (f j) μ) :
    ∫ ω, (∏ j ∈ s, f j ω) ∂μ = ∏ j ∈ s, ∫ ω, f j ω ∂μ := by
  have heq := (hf_indep.precomp (g := (Subtype.val : s → ι)) Subtype.val_injective
    ).integral_fun_prod_eq_prod_integral (fun j : s ↦ hf_meas j.1 j.2)
  refine (?_ : ∫ ω, (∏ j ∈ s, f j ω) ∂μ = ∫ ω, (∏ j : s, f j.1 ω) ∂μ).trans
    (heq.trans (Finset.prod_coe_sort s (fun j ↦ ∫ ω, f j ω ∂μ)))
  congr 1; ext ω; exact (Finset.prod_coe_sort s (fun j ↦ f j ω)).symm

private theorem integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]; exact ⟨integrable_zero Ω ℝ μ, trivial⟩
  | insert a t hat ih =>
    obtain ⟨hint_t, hsum_t⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha := hf a (Finset.mem_insert_self a t)
    rw [show (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω from
      funext fun _ ↦ Finset.sum_insert hat, Finset.sum_insert hat]
    exact ⟨ha.add hint_t, (integral_add ha hint_t).trans (by rw [hsum_t])⟩

/-- Expected path-magnitude diagonal entry on a probability space: for any finite acyclic DAG `G`
and independent random parameters `Θ : DagParam G → Ω → ℝ` with integrable squares, the expected
`i`-th diagonal entry of `∂Φ(Θ)ᵀ ∂Φ(Θ)` equals the sum over output paths containing `i` of the
product of second moments along the remaining parameters of each path. -/
theorem dag_expected_gramDiag_eq (hG : G.IsAcyclic) (i : DagParam G)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam G → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ) :
    let _ := fintypeOutputPath G hG
    ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ * pathLiftJacobian G (fun j ↦ Θ j ω)) i i ∂μ =
      ∑ p ∈ Finset.univ.filter (fun p : OutputPath G ↦ i ∈ p.paramFinset G),
        ∏ j ∈ (p.paramFinset G).erase i, ∫ ω, (Θ j ω) ^ 2 ∂μ := by
  intro _
  have hsq_indep : iIndepFun (fun j ω ↦ (Θ j ω) ^ 2) μ :=
    hΘ_indep.comp (fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  rw [show (fun ω ↦ ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian G (fun j ↦ Θ j ω)) i i) =
      fun ω ↦ ∑ p ∈ Finset.univ.filter (fun p : OutputPath G ↦ i ∈ p.paramFinset G),
        ∏ j ∈ (p.paramFinset G).erase i, (Θ j ω) ^ 2 from
      funext fun ω ↦ dag_gramDiag_eq G hG (fun j ↦ Θ j ω) i,
    (integral_finset_sum_real _ fun _ _ ↦
      integrable_finset_prod_of_iIndepFun hsq_indep _ fun j _ ↦ hΘ_sq j).2]
  exact Finset.sum_congr rfl fun _ _ ↦
    integral_finset_prod_of_iIndepFun hsq_indep _ fun j _ ↦ (hΘ_sq j).aestronglyMeasurable

end DagExpectedMagnitude

section RademacherWitness

/-- Product centered Rademacher probability measure on `ι → ℝ`, built from
`TauCeti.Probability.rademacherMeasure`. -/
noncomputable abbrev rademacherProdMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)

/-- Independent centered Rademacher parameter family taking values `±√(v j)` at coordinate `j`. -/
noncomputable def rademacherInitParams {ι : Type*} (v : ι → ℝ) (j : ι) (ω : ι → ℝ) : ℝ :=
  Real.sqrt (v j) * ω j

lemma rademacherInitParams_def {ι : Type*} (v : ι → ℝ) :
    rademacherInitParams v = fun j (ω : ι → ℝ) ↦ Real.sqrt (v j) * ω j := by rfl

@[simp, grind =] theorem rademacherInitParams_apply {ι : Type*} (v : ι → ℝ) (j : ι)
    (ω : ι → ℝ) :
    rademacherInitParams v j ω = Real.sqrt (v j) * ω j := by rfl

/-- Each coordinate `rademacherInitParams v j` is measurable on `ι → ℝ`. -/
theorem measurable_rademacherInitParams {ι : Type*} (v : ι → ℝ) (j : ι) :
    Measurable (rademacherInitParams v j) :=
  measurable_const.mul (measurable_pi_apply j)

/-- Mutual independence of `rademacherInitParams v` under `rademacherProdMeasure ι`. -/
theorem iIndepFun_rademacherInitParams {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    iIndepFun (rademacherInitParams v) (rademacherProdMeasure ι) := by
  rw [rademacherInitParams_def]
  exact iIndepFun_pi fun j ↦ (measurable_const.mul measurable_id).aemeasurable

private theorem integral_comp_eval_rademacherProdMeasure {ι : Type*} [Fintype ι] (j : ι)
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable g TauCeti.Probability.rademacherMeasure) :
    ∫ ω, g (ω j) ∂rademacherProdMeasure ι =
      ∫ x, g x ∂TauCeti.Probability.rademacherMeasure := by
  have hmp : MeasurePreserving (Function.eval j) (rademacherProdMeasure ι)
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) j
  have hmap := integral_map (measurable_pi_apply j).aemeasurable (f := g)
    (μ := rademacherProdMeasure ι) (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Square-integrability of each coordinate `rademacherInitParams v j` under
`rademacherProdMeasure ι`. -/
theorem integrable_sq_rademacherInitParams {ι : Type*} [Fintype ι] (v : ι → ℝ) (j : ι) :
    Integrable (fun ω ↦ (rademacherInitParams v j ω) ^ 2) (rademacherProdMeasure ι) := by
  have hmp : MeasurePreserving (Function.eval j) (rademacherProdMeasure ι)
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) j
  have hsq : Integrable (fun ω : ι → ℝ ↦ (ω j) ^ 2) (rademacherProdMeasure ι) :=
    hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  simpa only [rademacherInitParams_apply, mul_pow] using hsq.const_mul (Real.sqrt (v j) ^ 2)

/-- Every coordinate of `rademacherInitParams v` is centered (has expectation `0`). -/
theorem integral_rademacherInitParams_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) (j : ι) :
    ∫ ω, rademacherInitParams v j ω ∂rademacherProdMeasure ι = 0 := by
  have h := integral_comp_eval_rademacherProdMeasure j (fun x : ℝ ↦ Real.sqrt (v j) * x)
    (continuous_const.mul continuous_id).aestronglyMeasurable
  rw [rademacherInitParams_def]
  exact h.trans (by
    rw [integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero])

/-- For `0 ≤ v j`, the second moment of `rademacherInitParams v j` equals `v j`. -/
theorem integral_sq_rademacherInitParams {ι : Type*} [Fintype ι] (v : ι → ℝ) (j : ι)
    (hv : 0 ≤ v j) :
    ∫ ω, (rademacherInitParams v j ω) ^ 2 ∂rademacherProdMeasure ι = v j := by
  have h := integral_comp_eval_rademacherProdMeasure j (fun x : ℝ ↦ (Real.sqrt (v j) * x) ^ 2)
    ((continuous_const.mul continuous_id).pow 2).aestronglyMeasurable
  rw [rademacherInitParams_def]
  refine h.trans ?_
  simp_rw [mul_pow, Real.sq_sqrt hv]
  rw [integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure 2]
  norm_num

end RademacherWitness

/-! ### 2. Concrete Layered Fully-Connected ReLU Digraph, Path Bijection, and Path Counts -/

section LayeredDigraph

/-- Neurons `⟨l, idx⟩` of a layered fully-connected network of depth `L` and widths `n`. -/
abbrev LfcnVertex (L : ℕ) (n : Fin (L + 1) → ℕ) : Type := Σ l : Fin (L + 1), Fin (n l)

/-- Directed graph of a layered fully-connected network of depth `L` and widths `n`:
every neuron in layer `l` connects to every neuron in layer `l + 1`. -/
def lfcnDigraph (L : ℕ) (n : Fin (L + 1) → ℕ) : Digraph (LfcnVertex L n) where
  Adj u v := u.1.1 + 1 = v.1.1

lemma lfcnDigraph_def (L : ℕ) (n : Fin (L + 1) → ℕ) :
    lfcnDigraph L n = ⟨fun u v : LfcnVertex L n ↦ u.1.1 + 1 = v.1.1⟩ := by rfl

@[simp, grind =] theorem lfcnDigraph_adj {L : ℕ} {n : Fin (L + 1) → ℕ} (u v : LfcnVertex L n) :
    (lfcnDigraph L n).Adj u v ↔ u.1.1 + 1 = v.1.1 := by rfl

/-- Decidable adjacency on `lfcnDigraph L n`. -/
instance instDecidableRelLfcnDigraphAdj (L : ℕ) (n : Fin (L + 1) → ℕ) :
    DecidableRel (lfcnDigraph L n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1.1 + 1 = v.1.1))

/-- Compact `DecidableEq` instance on `DagParam (lfcnDigraph L n)`. -/
instance instDecidableEqLfcnDagParam (L : ℕ) (n : Fin (L + 1) → ℕ) :
    DecidableEq (DagParam (lfcnDigraph L n)) := inferInstance

private theorem transGen_lfcnDigraph_lt {L : ℕ} {n : Fin (L + 1) → ℕ} {u v : LfcnVertex L n}
    (h : Relation.TransGen (lfcnDigraph L n).Adj u v) : u.1.1 < v.1.1 := by
  induction h with
  | single h => rw [lfcnDigraph_adj] at h; omega
  | tail _ h ih => rw [lfcnDigraph_adj] at h; omega

/-- Every layered fully-connected network digraph `lfcnDigraph L n` is acyclic. -/
theorem isAcyclic_lfcnDigraph (L : ℕ) (n : Fin (L + 1) → ℕ) : (lfcnDigraph L n).IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun v hv ↦ Nat.lt_irrefl v.1.1 (transGen_lfcnDigraph_lt hv)

/-- Input neurons of `lfcnDigraph L n` (for positive widths) are the neurons in layer `0`. -/
theorem mem_inNeurons_lfcnDigraph (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (v : LfcnVertex L n) : v ∈ inNeurons (lfcnDigraph L n) ↔ v.1.1 = 0 := by
  rw [mem_inNeurons_iff]
  refine ⟨fun hv ↦ ?_, fun hv u hadj ↦ by rw [lfcnDigraph_adj] at hadj; omega⟩
  by_contra hne
  exact hv ⟨⟨v.1.1 - 1, by omega⟩, ⟨0, hn _⟩⟩ ((lfcnDigraph_adj _ _).mpr (by dsimp; omega))

/-- Output neurons of `lfcnDigraph L n` (for positive widths) are the neurons in layer `L`. -/
theorem mem_outNeurons_lfcnDigraph (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (v : LfcnVertex L n) : v ∈ outNeurons (lfcnDigraph L n) ↔ v.1.1 = L := by
  rw [mem_outNeurons_iff]
  refine ⟨fun hv ↦ ?_, fun hv w hadj ↦ by rw [lfcnDigraph_adj] at hadj; have := w.1.2; omega⟩
  by_contra hne
  exact hv ⟨⟨v.1.1 + 1, by have := v.1.2; omega⟩, ⟨0, hn _⟩⟩ ((lfcnDigraph_adj _ _).mpr rfl)

/-- Hidden neurons of `lfcnDigraph L n` (for positive widths) are those with `0 < v.1.1 < L`. -/
theorem mem_hiddenNeurons_lfcnDigraph (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (v : LfcnVertex L n) : v ∈ hiddenNeurons (lfcnDigraph L n) ↔ 0 < v.1.1 ∧ v.1.1 < L := by
  rw [hiddenNeurons_def, Finset.mem_sdiff, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and, mem_inNeurons_lfcnDigraph L n hn,
    mem_outNeurons_lfcnDigraph L n hn]; have := v.1.2; omega

/-- Affine transformation layer `k ∈ Fin L` of a directed edge in `lfcnDigraph L n`. -/
def lfcnEdgeLayer {L : ℕ} {n : Fin (L + 1) → ℕ} (e : DagEdge (lfcnDigraph L n)) : Fin L :=
  ⟨e.1.1.1.1, by have := (lfcnDigraph_adj _ _).mp e.2; have := e.1.2.1.2; omega⟩

lemma lfcnEdgeLayer_def {L : ℕ} {n : Fin (L + 1) → ℕ} (e : DagEdge (lfcnDigraph L n)) :
    lfcnEdgeLayer e =
      ⟨e.1.1.1.1, by have := (lfcnDigraph_adj _ _).mp e.2; have := e.1.2.1.2; omega⟩ := by rfl

@[simp, grind =] theorem val_lfcnEdgeLayer {L : ℕ} {n : Fin (L + 1) → ℕ}
    (e : DagEdge (lfcnDigraph L n)) : (lfcnEdgeLayer e).1 = e.1.1.1.1 := by rfl

private theorem hiddenNeuron_layer_bounds {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HiddenNeuron (lfcnDigraph L n)) : 0 < h.1.1.1 ∧ h.1.1.1 < L := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := (mem_hiddenNeurons_iff (lfcnDigraph L n)).mp h.2
  rw [lfcnDigraph_adj] at hu hw; have := w.1.2; omega

/-- Affine transformation layer `k ∈ Fin L` (`k = h.1.1.1 - 1`) of a hidden bias parameter `h`. -/
def lfcnBiasLayer {L : ℕ} {n : Fin (L + 1) → ℕ} (h : HiddenNeuron (lfcnDigraph L n)) : Fin L :=
  ⟨h.1.1.1 - 1, by have := hiddenNeuron_layer_bounds h; omega⟩

lemma lfcnBiasLayer_def {L : ℕ} {n : Fin (L + 1) → ℕ} (h : HiddenNeuron (lfcnDigraph L n)) :
    lfcnBiasLayer h = ⟨h.1.1.1 - 1, by have := hiddenNeuron_layer_bounds h; omega⟩ := by rfl

@[simp, grind =] theorem val_lfcnBiasLayer {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HiddenNeuron (lfcnDigraph L n)) : (lfcnBiasLayer h).1 = h.1.1.1 - 1 := by rfl

/-- Transformation layer `k ∈ Fin L` of any edge or hidden bias parameter in `lfcnDigraph L n`. -/
def lfcnParamLayer {L : ℕ} {n : Fin (L + 1) → ℕ} : DagParam (lfcnDigraph L n) → Fin L :=
  Sum.elim lfcnEdgeLayer lfcnBiasLayer

lemma lfcnParamLayer_def {L : ℕ} {n : Fin (L + 1) → ℕ} :
    lfcnParamLayer (L := L) (n := n) = Sum.elim lfcnEdgeLayer lfcnBiasLayer := by rfl

@[simp, grind =] theorem lfcnParamLayer_inl {L : ℕ} {n : Fin (L + 1) → ℕ}
    (e : DagEdge (lfcnDigraph L n)) : lfcnParamLayer (Sum.inl e) = lfcnEdgeLayer e := by rfl

@[simp, grind =] theorem lfcnParamLayer_inr {L : ℕ} {n : Fin (L + 1) → ℕ}
    (h : HiddenNeuron (lfcnDigraph L n)) : lfcnParamLayer (Sum.inr h) = lfcnBiasLayer h := by rfl

private theorem layer_le_of_arrowWalk {L : ℕ} {n : Fin (L + 1) → ℕ} {u v : LfcnVertex L n}
    (w : TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom u v) : u.1.1 ≤ v.1.1 := by
  induction w with
  | nil => exact le_rfl
  | cons _ e ih => have := (lfcnDigraph_adj _ _).mp e.down; omega

private def walkCoord {L : ℕ} {n : Fin (L + 1) → ℕ} {u v : LfcnVertex L n}
    (w : TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom u v)
    (l : Fin (L + 1)) (hl : u.1.1 ≤ l.1 ∧ l.1 ≤ v.1.1) : Fin (n l) :=
  match v, w with
  | _, .nil _ => (Fin.ext (by omega) : u.1 = l) ▸ u.2
  | v, .cons q e =>
    if hlv : l = v.1 then hlv ▸ v.2
    else walkCoord q l ⟨hl.1, by
      have := (lfcnDigraph_adj _ _).mp e.down; have : l.1 ≠ v.1.1 := fun h ↦ hlv (Fin.ext h); omega⟩

private theorem walkCoord_last {L : ℕ} {n : Fin (L + 1) → ℕ} {u v : LfcnVertex L n}
    (w : TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom u v) :
    walkCoord w v.1 ⟨layer_le_of_arrowWalk w, le_rfl⟩ = v.2 := by cases w <;> simp [walkCoord]

private theorem walkCoord_cons_of_le {L : ℕ} {n : Fin (L + 1) → ℕ} {u x v : LfcnVertex L n}
    (q : TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom u x) (e : (lfcnDigraph L n).AdjHom x v)
    (l : Fin (L + 1)) (hl : u.1.1 ≤ l.1 ∧ l.1 ≤ v.1.1) (hlx : l.1 ≤ x.1.1) :
    walkCoord (q.cons e) l hl = walkCoord q l ⟨hl.1, hlx⟩ := by
  have hne : l ≠ v.1 := fun h ↦ by
    have := (lfcnDigraph_adj _ _).mp e.down; have := congrArg Fin.val h; omega
  simp [walkCoord, hne]

private theorem walkCoord_first {L : ℕ} {n : Fin (L + 1) → ℕ} {u v : LfcnVertex L n}
    (w : TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom u v) :
    walkCoord w u.1 ⟨le_rfl, layer_le_of_arrowWalk w⟩ = u.2 := by
  induction w with
  | nil => rfl
  | cons q e ih => rw [walkCoord_cons_of_le q e u.1 _ (layer_le_of_arrowWalk q)]; exact ih

private def tupleVert {L : ℕ} {n : Fin (L + 1) → ℕ} {s : ℕ}
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1))
    (t : ℕ) (hst : s ≤ t) (ht : t < L + 1) : LfcnVertex L n := ⟨⟨t, ht⟩, f ⟨⟨t, ht⟩, hst⟩⟩

private theorem tupleVert_eq_of_eq {L : ℕ} {n : Fin (L + 1) → ℕ} {s t : ℕ}
    (hs : s < L + 1) (hst : s ≤ t) (ht : t < L + 1) (hts : t = s)
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) :
    tupleVert f s le_rfl hs = tupleVert f t hst ht := by subst hts; rfl

private theorem walkCoord_cast_nil {L : ℕ} {n : Fin (L + 1) → ℕ} {x y : LfcnVertex L n}
    (hxy : x = y) (l : Fin (L + 1)) (hl : x.1.1 ≤ l.1 ∧ l.1 ≤ y.1.1) :
    walkCoord (Eq.ndrec (motive := fun z ↦ TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom x z)
      (TauCeti.ArrowWalk.nil x) hxy) l hl = (Fin.ext (by subst hxy; omega) : x.1 = l) ▸ x.2 := by
  subst hxy; rfl

private theorem arrows_cast_nil {L : ℕ} {n : Fin (L + 1) → ℕ} {x y : LfcnVertex L n} (hxy : x = y) :
    (Eq.ndrec (motive := fun z ↦ TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom x z)
      (TauCeti.ArrowWalk.nil x) hxy).arrows = [] := by
  subst hxy; exact TauCeti.ArrowWalk.arrows_nil x

private def tupleWalkTo {L : ℕ} {n : Fin (L + 1) → ℕ} {s : ℕ} (hs : s < L + 1)
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) :
    (t : ℕ) → (hst : s ≤ t) → (ht : t < L + 1) →
      TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom (tupleVert f s le_rfl hs) (tupleVert f t hst ht)
  | 0, hst, ht =>
    Eq.ndrec (motive := fun z ↦ TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom _ z)
      (TauCeti.ArrowWalk.nil _)
      (tupleVert_eq_of_eq hs hst ht (Nat.eq_zero_of_le_zero hst).symm f)
  | t + 1, hst, ht =>
    if hts : t + 1 = s then
      Eq.ndrec (motive := fun z ↦ TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom _ z)
        (TauCeti.ArrowWalk.nil _) (tupleVert_eq_of_eq hs hst ht hts f)
    else (tupleWalkTo hs f t (by omega) (by omega)).cons ⟨(lfcnDigraph_adj _ _).mpr rfl⟩

private theorem walkCoord_tupleWalkTo {L : ℕ} {n : Fin (L + 1) → ℕ} {s : ℕ} (hs : s < L + 1)
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1))
    (t : ℕ) (hst : s ≤ t) (ht : t < L + 1) (l : Fin (L + 1)) (hl : s ≤ l.1 ∧ l.1 ≤ t) :
    walkCoord (tupleWalkTo hs f t hst ht) l hl = f ⟨l, hl.1⟩ := by
  induction t with
  | zero =>
    dsimp only [tupleWalkTo]; refine (walkCoord_cast_nil _ l hl).trans ?_
    have hls : (⟨s, hs⟩ : Fin (L + 1)) = l := Fin.ext (by dsimp; omega)
    dsimp only [tupleVert]; cases hls; rfl
  | succ t ih =>
    by_cases hts : t + 1 = s
    · dsimp only [tupleWalkTo]; simp only [hts, ↓reduceDIte]
      refine (walkCoord_cast_nil _ l hl).trans ?_
      have hls : (⟨s, hs⟩ : Fin (L + 1)) = l := Fin.ext (by dsimp; omega)
      dsimp only [tupleVert]; cases hls; rfl
    · by_cases hlt : l.1 = t + 1
      · have hle : l = ⟨t + 1, ht⟩ := Fin.ext hlt
        subst hle; exact walkCoord_last (tupleWalkTo hs f (t + 1) hst ht)
      · have hlx : l.1 ≤ t := by omega
        dsimp only [tupleWalkTo]; simp only [hts, ↓reduceDIte]
        rw [walkCoord_cons_of_le _ _ l hl hlx]; exact ih (by omega) (by omega) ⟨hl.1, hlx⟩

private theorem arrowWalk_eq_of_walkCoord_eq {L : ℕ} {n : Fin (L + 1) → ℕ} {u v : LfcnVertex L n}
    (w₁ w₂ : TauCeti.ArrowWalk (lfcnDigraph L n).AdjHom u v)
    (hcoord : ∀ (l : Fin (L + 1)) (hl : u.1.1 ≤ l.1 ∧ l.1 ≤ v.1.1),
      walkCoord w₁ l hl = walkCoord w₂ l hl) : w₁ = w₂ := by
  induction w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons q₂ e₂ =>
      exfalso; have := layer_le_of_arrowWalk q₂; have := (lfcnDigraph_adj _ _).mp e₂.down; omega
  | @cons x₁ v w₁ e₁ ih =>
    cases w₂ with
    | nil =>
      exfalso; have := layer_le_of_arrowWalk w₁; have := (lfcnDigraph_adj _ _).mp e₁.down; omega
    | @cons x₂ _ w₂ e₂ =>
      have hx_layer : x₁.1 = x₂.1 := Fin.ext (by
        have := (lfcnDigraph_adj _ _).mp e₁.down; have := (lfcnDigraph_adj _ _).mp e₂.down; omega)
      have hx_eq : x₁ = x₂ := by
        rcases x₁ with ⟨lx₁, ix₁⟩; rcases x₂ with ⟨lx₂, ix₂⟩
        dsimp only at hx_layer; subst hx_layer; congr 1
        have hlx : u.1.1 ≤ lx₁.1 ∧ lx₁.1 ≤ v.1.1 := ⟨layer_le_of_arrowWalk w₁, by
          have := (lfcnDigraph_adj _ _).mp e₁.down; dsimp only at this; omega⟩
        have hc := hcoord lx₁ hlx
        rwa [walkCoord_cons_of_le w₁ e₁ lx₁ hlx le_rfl,
          walkCoord_cons_of_le w₂ e₂ lx₁ hlx le_rfl, walkCoord_last, walkCoord_last] at hc
      subst hx_eq; have he_eq : e₁ = e₂ := by cases e₁; cases e₂; rfl
      subst he_eq; congr 1; refine ih w₂ fun l hl ↦ ?_
      have hlv : u.1.1 ≤ l.1 ∧ l.1 ≤ v.1.1 :=
        ⟨hl.1, by have := (lfcnDigraph_adj _ _).mp e₁.down; omega⟩
      have hc := hcoord l hlv
      rwa [walkCoord_cons_of_le w₁ e₁ l hlv hl.2, walkCoord_cons_of_le w₂ e₁ l hlv hl.2] at hc

private def tupleOutputPath {L : ℕ} {n : Fin (L + 1) → ℕ} (hn : ∀ l, 0 < n l) {s : ℕ}
    (hs : s < L) (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) :
    OutputPath (lfcnDigraph L n) :=
  let u₀ := tupleVert f s le_rfl (Nat.lt_succ_of_lt hs)
  let v₀ := tupleVert f L (Nat.le_of_lt hs) (Nat.lt_succ_self L)
  have hu₀ : u₀ ∈ inNeurons (lfcnDigraph L n) ∨ u₀ ∈ hiddenNeurons (lfcnDigraph L n) :=
    if hs0 : s = 0 then Or.inl ((mem_inNeurons_lfcnDigraph L n hn u₀).mpr hs0)
    else Or.inr ((mem_hiddenNeurons_lfcnDigraph L n hn u₀).mpr
      ⟨by dsimp [u₀, tupleVert]; omega, hs⟩)
  ⟨⟨u₀, hu₀⟩, ⟨v₀, (mem_outNeurons_lfcnDigraph L n hn v₀).mpr rfl⟩,
    tupleWalkTo (Nat.lt_succ_of_lt hs) f L (Nat.le_of_lt hs) (Nat.lt_succ_self L)⟩

private theorem lfcn_outputPath_eq_of_walkCoord {L : ℕ} {n : Fin (L + 1) → ℕ}
    {p q : OutputPath (lfcnDigraph L n)} (h1 : p.1.1 = q.1.1) (h2 : p.2.1.1 = q.2.1.1)
    (hcoord : ∀ (l : Fin (L + 1)) (hlp : p.1.1.1.1 ≤ l.1 ∧ l.1 ≤ p.2.1.1.1.1),
      walkCoord p.2.2 l hlp = walkCoord q.2.2 l ⟨h1 ▸ hlp.1, h2 ▸ hlp.2⟩) : p = q := by
  rcases p with ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, w₁⟩; rcases q with ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩, w₂⟩
  dsimp only at h1 h2 hcoord; subst h1 h2; congr 2; exact arrowWalk_eq_of_walkCoord_eq w₁ w₂ hcoord

/-- Explicit bijection between output paths of `lfcnDigraph L n` starting in neuron-layer `s`
(`s < L`) and neuron-index tuples `(l : { l : Fin (L + 1) // s ≤ l.1 }) → Fin (n l.1)`. -/
def lfcnOutputPathEquiv (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l) {s : ℕ} (hs : s < L) :
    { p : OutputPath (lfcnDigraph L n) // p.1.1.1.1 = s } ≃
      (∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) where
  toFun p l := walkCoord p.1.2.2 l.1 ⟨by rw [p.2]; exact l.2, by
    rw [(mem_outNeurons_lfcnDigraph L n hn p.1.2.1.1).mp p.1.2.1.2]; exact Nat.le_of_lt_succ l.1.2⟩
  invFun f := ⟨tupleOutputPath hn hs f, rfl⟩
  left_inv := fun ⟨p, hus⟩ ↦ by
    let f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1) := fun l ↦
      walkCoord p.2.2 l.1 ⟨by rw [hus]; exact l.2, by
        rw [(mem_outNeurons_lfcnDigraph L n hn p.2.1.1).mp p.2.1.2]; exact Nat.le_of_lt_succ l.1.2⟩
    have hvL : p.2.1.1.1.1 = L := (mem_outNeurons_lfcnDigraph L n hn p.2.1.1).mp p.2.1.2
    have h1 : (tupleOutputPath hn hs f).1.1 = p.1.1 := by
      rcases p with ⟨⟨⟨lu, iu⟩, hu⟩, v, w⟩; dsimp only at hus
      have hlu : (⟨s, Nat.lt_succ_of_lt hs⟩ : Fin (L + 1)) = lu := Fin.ext hus.symm
      dsimp only [tupleOutputPath, tupleVert]; subst hlu; congr 1; exact walkCoord_first w
    have h2 : (tupleOutputPath hn hs f).2.1.1 = p.2.1.1 := by
      rcases p with ⟨u, ⟨⟨lv, iv⟩, hv⟩, w⟩; dsimp only at hvL
      have hlv : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = lv := Fin.ext hvL.symm
      dsimp only [tupleOutputPath, tupleVert]; subst hlv; congr 1; exact walkCoord_last w
    exact Subtype.ext (lfcn_outputPath_eq_of_walkCoord h1 h2 fun l hlp ↦
      walkCoord_tupleWalkTo _ f L _ _ l hlp)
  right_inv f := funext fun l ↦ walkCoord_tupleWalkTo (Nat.lt_succ_of_lt hs) f L
    (Nat.le_of_lt hs) (Nat.lt_succ_self L) l.1 ⟨l.2, Nat.le_of_lt_succ l.1.2⟩

private theorem symm_lfcnOutputPathEquiv_val {L : ℕ} {n : Fin (L + 1) → ℕ} (hn : ∀ l, 0 < n l)
    {s : ℕ} (hs : s < L) (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) :
    ((lfcnOutputPathEquiv L n hn hs).symm f).1 = tupleOutputPath hn hs f := by rfl

private def tupleEdge {L : ℕ} {n : Fin (L + 1) → ℕ} {s : ℕ}
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) (m : Fin L) (hm : s ≤ m.1) :
    DagEdge (lfcnDigraph L n) :=
  ⟨(⟨m.castSucc, f ⟨m.castSucc, hm⟩⟩, ⟨m.succ, f ⟨m.succ, Nat.le_succ_of_le hm⟩⟩),
    (lfcnDigraph_adj _ _).mpr rfl⟩

private theorem arrows_toFinset_tupleWalkTo {L : ℕ} {n : Fin (L + 1) → ℕ} {s : ℕ}
    (hs : s < L + 1) (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1))
    (t : ℕ) (hst : s ≤ t) (ht : t < L + 1) :
    (((tupleWalkTo hs f t hst ht).arrows.map (fun a ↦
        (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩ : DagParam (lfcnDigraph L n)))).toFinset) =
      (Finset.univ.filter (fun m : Fin L ↦ s ≤ m.1 ∧ m.1 < t)).attach.image
        (fun m ↦ Sum.inl (tupleEdge f m.1 (Finset.mem_filter.mp m.2).2.1)) := by
  induction t with
  | zero =>
    dsimp only [tupleWalkTo]; rw [arrows_cast_nil, List.map_nil, List.toFinset_nil]; ext; simp
  | succ t ih =>
    by_cases hts : t + 1 = s
    · dsimp only [tupleWalkTo]; simp only [hts, ↓reduceDIte]
      rw [arrows_cast_nil, List.map_nil, List.toFinset_nil]; ext x
      simp only [Finset.notMem_empty, false_iff, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_filter, Finset.mem_univ]
      rintro ⟨m, ⟨_, _⟩, -⟩; omega
    · dsimp only [tupleWalkTo]; simp only [hts, ↓reduceDIte]
      rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.toFinset_append,
        ih (by omega) (by omega)]; ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.insert_empty, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (⟨m, ⟨hms, _⟩, rfl⟩ | rfl)
        · exact ⟨m, ⟨hms, by omega⟩, rfl⟩
        · exact ⟨⟨t, by omega⟩, ⟨by dsimp; omega, Nat.lt_succ_self t⟩, rfl⟩
      · rintro ⟨m, ⟨hms, _⟩, rfl⟩
        by_cases hmt : m.1 = t
        · right; rcases m with ⟨mv, hmv⟩; dsimp only at hmt; subst hmt; rfl
        · exact Or.inl ⟨m, ⟨hms, by omega⟩, rfl⟩

private theorem mem_paramFinset_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (p : OutputPath G) (h : HiddenNeuron G) :
    Sum.inr h ∈ p.paramFinset G ↔ p.1.1 = h.1 := by
  rw [OutputPath.paramFinset_def, Finset.mem_union]
  have hnot_l : Sum.inr h ∉ (p.2.2.arrows.map (fun a ↦
      (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩ : DagParam G))).toFinset := by
    rw [List.mem_toFinset, List.mem_map]; rintro ⟨_, -, heq⟩; exact Sum.inl_ne_inr heq
  simp only [hnot_l, false_or]
  by_cases hin : p.1.1 ∈ inNeurons G
  · simp only [hin, ↓reduceDIte, Finset.notMem_empty, false_iff]
    exact fun heq ↦ notMem_inNeurons_of_mem_hiddenNeurons G h.2 (heq ▸ hin)
  · simp only [hin, ↓reduceDIte, Finset.mem_singleton, Sum.inr.injEq, Subtype.ext_iff]
    exact eq_comm

private theorem mem_paramFinset_inl_tupleOutputPath {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {s : ℕ} (hs : s < L)
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) (e : DagEdge (lfcnDigraph L n)) :
    Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) (tupleOutputPath hn hs f) ↔
      ∃ he_s : s ≤ e.1.1.1.1, f ⟨e.1.1.1, he_s⟩ = e.1.1.2 ∧
        f ⟨e.1.2.1, by have := (lfcnDigraph_adj _ _).mp e.2; omega⟩ = e.1.2.2 := by
  rw [OutputPath.paramFinset_def, Finset.mem_union]
  have hnot_r : (Sum.inl e : DagParam (lfcnDigraph L n)) ∉
      (if h : (tupleOutputPath hn hs f).1.1 ∈ inNeurons (lfcnDigraph L n) then (∅ : Finset _)
       else {Sum.inr ⟨(tupleOutputPath hn hs f).1.1,
         (tupleOutputPath hn hs f).1.2.resolve_left h⟩}) := by split_ifs <;> simp
  simp only [hnot_r, or_false]; dsimp only [tupleOutputPath]; rw [arrows_toFinset_tupleWalkTo]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
    Finset.mem_univ, Sum.inl.injEq]
  refine ⟨fun ⟨m, ⟨hms, _⟩, hm_eq⟩ ↦ ?_, fun ⟨he_s, hf1, hf2⟩ ↦ ?_⟩
  · subst hm_eq; exact ⟨hms, rfl, rfl⟩
  · rcases e with ⟨⟨⟨⟨l1, hl1⟩, i1⟩, ⟨⟨l2, hl2⟩, i2⟩⟩, hadj⟩
    have hadj' : l1 + 1 = l2 := (lfcnDigraph_adj _ _).mp hadj
    dsimp only at he_s hf1 hf2; subst hadj'
    refine ⟨⟨l1, by omega⟩, ⟨he_s, by dsimp; omega⟩, Subtype.ext ?_⟩
    dsimp only [tupleEdge, Fin.castSucc_mk, Fin.succ_mk]; rw [hf1, hf2]

private theorem card_pi_subtype_fix {L s : ℕ} (n : Fin (L + 1) → ℕ)
    (P : { l : Fin (L + 1) // s ≤ l.1 } → Prop) [DecidablePred P]
    (v : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, P l → Fin (n l.1))
    (Q : Fin (L + 1) → Prop) [DecidablePred Q]
    (hPQ : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, ¬ P l ↔ Q l.1) :
    Fintype.card { f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1) //
      ∀ l (hl : P l), f l = v l hl } =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ s ≤ j.1 ∧ Q j), n j := by
  have hc : Fintype.card { f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1) //
      ∀ l (hl : P l), f l = v l hl } =
      Fintype.card (∀ l : { l : { l : Fin (L + 1) // s ≤ l.1 } // ¬ P l }, Fin (n l.1.1)) :=
    Fintype.card_congr
      { toFun := fun f l ↦ f.1 l.1
        invFun := fun g ↦ ⟨fun l ↦ if hl : P l then v l hl else g ⟨l, hl⟩,
          fun l hl ↦ by simp [hl]⟩
        left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun l ↦ by
          dsimp only; split_ifs with hl
          · exact (hf l hl).symm
          · rfl
        right_inv := fun g ↦ by ext ⟨l, hl⟩; simp [hl] }
  rw [hc, Fintype.card_pi]; simp only [Fintype.card_fin]
  rw [← Finset.prod_coe_sort (Finset.univ.filter (fun j : Fin (L + 1) ↦ s ≤ j.1 ∧ Q j))]
  exact Fintype.prod_equiv
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, (hPQ x.1).mp x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩,
        (hPQ ⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩).mpr (Finset.mem_filter.mp y.2).2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)

private theorem card_layer_edge_paths (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    {s : ℕ} (hs : s < L) (k : Fin L) (hsk : s ≤ k.1)
    (e : DagEdge (lfcnDigraph L n)) (he : e.1.1.1.1 = k.1) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    (Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
      p.1.1.1.1 = s ∧ Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)).card =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦
        s ≤ j.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), n j := by
  intro _
  have he2 : e.1.2.1.1 = k.1 + 1 := by have := (lfcnDigraph_adj _ _).mp e.2; omega
  let a₁ : { l : Fin (L + 1) // s ≤ l.1 } := ⟨e.1.1.1, he ▸ hsk⟩
  let a₂ : { l : Fin (L + 1) // s ≤ l.1 } := ⟨e.1.2.1, by omega⟩
  have hne : a₁ ≠ a₂ := fun h ↦ by
    have := congrArg (fun x : { l : Fin (L + 1) // s ≤ l.1 } ↦ x.1.1) h
    dsimp only [a₁, a₂] at this; omega
  let P (l : { l : Fin (L + 1) // s ≤ l.1 }) : Prop := l = a₁ ∨ l = a₂
  let v : ∀ l, P l → Fin (n l.1) := fun l hl ↦
    if h1 : l = a₁ then (congrArg Subtype.val h1) ▸ e.1.1.2
    else (congrArg Subtype.val (hl.resolve_left h1)) ▸ e.1.2.2
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans
    (card_pi_subtype_fix n P v (fun j ↦ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1) fun l ↦ ?_)
  · refine
      { toFun := fun p ↦ ⟨lfcnOutputPathEquiv L n hn hs ⟨p.1, p.2.1⟩, fun l hl ↦ ?_⟩
        invFun := fun f ↦ ⟨tupleOutputPath hn hs f.1, rfl, ?_⟩
        left_inv := fun p ↦ by
          apply Subtype.ext; dsimp only
          rw [← symm_lfcnOutputPathEquiv_val hn hs]
          exact Subtype.ext_iff.mp ((lfcnOutputPathEquiv L n hn hs).symm_apply_apply ⟨p.1, p.2.1⟩)
        right_inv := fun f ↦ by
          apply Subtype.ext; exact (lfcnOutputPathEquiv L n hn hs).apply_symm_apply f.1 }
    · have hmem := p.2.2
      rw [← Subtype.ext_iff.mp ((lfcnOutputPathEquiv L n hn hs).symm_apply_apply ⟨p.1, p.2.1⟩),
        symm_lfcnOutputPathEquiv_val] at hmem
      obtain ⟨_, hf1, hf2⟩ := (mem_paramFinset_inl_tupleOutputPath hn hs _ e).mp hmem
      rcases hl with rfl | rfl
      · simp only [v, ↓reduceDIte]; exact hf1
      · simp only [v, hne.symm, ↓reduceDIte]; exact hf2
    · refine (mem_paramFinset_inl_tupleOutputPath hn hs f.1 e).mpr ⟨he ▸ hsk, ?_, ?_⟩
      · simpa [v] using f.2 a₁ (Or.inl rfl)
      · simpa [v, hne.symm] using f.2 a₂ (Or.inr rfl)
  · simp only [P, not_or, Subtype.ext_iff, Fin.ext_iff, a₁, a₂, he, he2]

/-- Path count for input-originating output paths passing through an edge `e` in layer `k`:
equals `∏ j ∈ {0, ..., L} \ {k, k + 1}, n j`. -/
theorem lfcn_input_edge_path_count (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (k : Fin L) (e : DagEdge (lfcnDigraph L n)) (he : e.1.1.1.1 = k.1) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    (Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
      p.1.1 ∈ inNeurons (lfcnDigraph L n) ∧
        Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)).card =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), n j := by
  intro _
  have hfilt : (Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
      p.1.1 ∈ inNeurons (lfcnDigraph L n) ∧
        Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)) =
      Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
        p.1.1.1.1 = 0 ∧ Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p) := by
    ext p; simp [mem_inNeurons_lfcnDigraph L n hn]
  rw [hfilt, card_layer_edge_paths L n hn (Nat.zero_lt_of_lt k.2) k (Nat.zero_le _) e he]
  exact Finset.prod_congr (by ext j; simp) (fun _ _ ↦ rfl)

/-- Path count for bias-originating output paths starting in neuron-layer `i + 1` (`i < k`) and
passing through an edge `e` in layer `k`: equals `∏ j ∈ {i + 1, ..., L} \ {k, k + 1}, n j`. -/
theorem lfcn_bias_edge_path_count (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (k i : Fin L) (hik : i.1 < k.1) (e : DagEdge (lfcnDigraph L n)) (he : e.1.1.1.1 = k.1) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    (Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
      p.1.1.1.1 = i.1 + 1 ∧ Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)).card =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦
        i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), n j :=
  card_layer_edge_paths L n hn (Nat.lt_of_le_of_lt hik k.2) k hik e he

/-- Repaired path count for output paths containing a hidden bias parameter `h` in
transformation-layer `k` (`h.1.1.1 = k + 1`): equals `∏ j ∈ {k + 2, ..., L}, n j`. -/
theorem lfcn_bias_path_count (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (k : ℕ) (h : HiddenNeuron (lfcnDigraph L n)) (hh : h.1.1.1 = k + 1) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    (Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
      Sum.inr h ∈ OutputPath.paramFinset (lfcnDigraph L n) p)).card =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ k + 2 ≤ j.1), n j := by
  intro _
  have hkL : k + 1 < L := by have := hiddenNeuron_layer_bounds h; omega
  let a₀ : { l : Fin (L + 1) // k + 1 ≤ l.1 } := ⟨h.1.1, by omega⟩
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans
    ((card_pi_subtype_fix n (fun l ↦ l = a₀)
      (fun l hl ↦ (congrArg Subtype.val hl) ▸ h.1.2) (fun j ↦ j.1 ≠ k + 1) ?_).trans
      (Finset.prod_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        fun _ _ ↦ rfl))
  · refine
      { toFun := fun p ↦
          have hp1 : p.1.1.1 = h.1 := (mem_paramFinset_inr _ p.1 h).mp p.2
          ⟨lfcnOutputPathEquiv L n hn hkL ⟨p.1, hp1 ▸ hh⟩, fun l hl ↦ by
            subst hl; dsimp only [lfcnOutputPathEquiv, Equiv.coe_fn_mk, a₀]
            revert hp1; rcases p with ⟨⟨⟨u, hu⟩, t, w⟩, hp⟩
            intro hp1; dsimp only at hp1; subst hp1; exact walkCoord_first w⟩
        invFun := fun f ↦ ⟨tupleOutputPath hn hkL f.1, (mem_paramFinset_inr _ _ h).mpr (by
          have hf0 := f.2 a₀ rfl
          rcases h with ⟨⟨lh, ih⟩, hh_mem⟩; dsimp only [a₀] at hf0 hh
          have hlh : (⟨k + 1, Nat.lt_succ_of_lt hkL⟩ : Fin (L + 1)) = lh := Fin.ext hh.symm
          dsimp only [tupleOutputPath, tupleVert]; subst hlh; congr 1)⟩
        left_inv := fun p ↦ by
          have hp1 : p.1.1.1 = h.1 := (mem_paramFinset_inr _ p.1 h).mp p.2
          apply Subtype.ext; dsimp only; rw [← symm_lfcnOutputPathEquiv_val hn hkL]
          exact Subtype.ext_iff.mp
            ((lfcnOutputPathEquiv L n hn hkL).symm_apply_apply ⟨p.1, hp1 ▸ hh⟩)
        right_inv := fun f ↦ by
          apply Subtype.ext; exact (lfcnOutputPathEquiv L n hn hkL).apply_symm_apply f.1 }
  · intro l; simp only [Subtype.ext_iff, Fin.ext_iff, a₀, hh]

end LayeredDigraph

/-! ### 3. Closed-Form Expected Path Magnitudes, Standard Initialization, and Counterexamples -/

section ClosedFormExpectations

private theorem image_lfcnParamLayer_tupleOutputPath {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) {s : ℕ} (hs : s < L)
    (f : ∀ l : { l : Fin (L + 1) // s ≤ l.1 }, Fin (n l.1)) :
    Set.InjOn lfcnParamLayer
        (OutputPath.paramFinset (lfcnDigraph L n) (tupleOutputPath hn hs f) :
          Set (DagParam (lfcnDigraph L n))) ∧
      Finset.image lfcnParamLayer
        (OutputPath.paramFinset (lfcnDigraph L n) (tupleOutputPath hn hs f)) =
        if s = 0 then Finset.univ else Finset.univ.filter (fun m : Fin L ↦ s - 1 ≤ m.1) := by
  let S := Finset.univ.filter (fun m : Fin L ↦ s ≤ m.1)
  let E := S.attach.image (fun m : { x // x ∈ S } ↦
    (Sum.inl (tupleEdge f m.1 (Finset.mem_filter.mp m.2).2) : DagParam (lfcnDigraph L n)))
  have hparam : OutputPath.paramFinset (lfcnDigraph L n) (tupleOutputPath hn hs f) =
      E ∪ (if h : (tupleOutputPath hn hs f).1.1 ∈ inNeurons (lfcnDigraph L n) then ∅
       else {Sum.inr ⟨(tupleOutputPath hn hs f).1.1,
         (tupleOutputPath hn hs f).1.2.resolve_left h⟩}) := by
    rw [OutputPath.paramFinset_def]; congr 1; dsimp only [tupleOutputPath, E, S]
    rw [arrows_toFinset_tupleWalkTo]; ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun ⟨m, ⟨hms, _⟩, hx⟩ ↦ ⟨m, hms, hx⟩, fun ⟨m, hms, hx⟩ ↦ ⟨m, ⟨hms, m.2⟩, hx⟩⟩
  have hin_iff : (tupleOutputPath hn hs f).1.1 ∈ inNeurons (lfcnDigraph L n) ↔ s = 0 :=
    mem_inNeurons_lfcnDigraph L n hn _
  have hne_eb : ∀ (m : Fin L) (hm : s ≤ m.1) (h : HiddenNeuron (lfcnDigraph L n)),
      h.1 = (tupleOutputPath hn hs f).1.1 → s ≠ 0 →
      lfcnParamLayer (Sum.inl (tupleEdge f m hm)) ≠ lfcnParamLayer (Sum.inr h) := by
    intro m hm h hh hs0 heq
    have hhl : h.1.1.1 = s := by rw [hh]; rfl
    have hval := congrArg Fin.val heq
    rw [lfcnParamLayer_inl, val_lfcnEdgeLayer, lfcnParamLayer_inr, val_lfcnBiasLayer, hhl] at hval
    simp only [tupleEdge, Fin.val_castSucc] at hval; omega
  constructor
  · intro x hx y hy hxy
    rw [Finset.mem_coe, hparam, Finset.mem_union] at hx hy
    simp only [E, S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ] at hx hy
    rcases hx with (⟨mx, hmx, rfl⟩ | hx_b) <;> rcases hy with (⟨my, hmy, rfl⟩ | hy_b)
    · have hm_eq : mx = my := Fin.ext (by simpa [tupleEdge] using congrArg Fin.val hxy)
      subst hm_eq; rfl
    · split_ifs at hy_b with hin
      · exact False.elim (Finset.notMem_empty _ hy_b)
      · rw [Finset.mem_singleton] at hy_b; subst hy_b
        exact False.elim (hne_eb mx hmx _ rfl (hin_iff.not.mp hin) hxy)
    · split_ifs at hx_b with hin
      · exact False.elim (Finset.notMem_empty _ hx_b)
      · rw [Finset.mem_singleton] at hx_b; subst hx_b
        exact False.elim (hne_eb my hmy _ rfl (hin_iff.not.mp hin) hxy.symm)
    · split_ifs at hx_b with hin
      · exact False.elim (Finset.notMem_empty _ hx_b)
      · simp only [hin, ↓reduceDIte, Finset.mem_singleton] at hx_b hy_b
        exact hx_b.trans hy_b.symm
  · rw [hparam, Finset.image_union]
    by_cases hs0 : s = 0
    · simp only [hin_iff.mpr hs0, ↓reduceDIte, hs0, ↓reduceIte, Finset.image_empty,
        Finset.union_empty]; dsimp only [E, S]; ext m
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨_, ⟨m, hs0 ▸ Nat.zero_le m.1, rfl⟩, rfl⟩⟩
    · simp only [hin_iff.not.mpr hs0, ↓reduceDIte, hs0, ↓reduceIte, Finset.image_singleton,
        lfcnParamLayer_inr]; dsimp only [E, S]; ext m
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton]
      refine ⟨?_, fun hm ↦ ?_⟩
      · rintro (⟨_, ⟨m', hm', rfl⟩, hmm'⟩ | rfl)
        · have : m'.1 = m.1 := by simpa [tupleEdge] using congrArg Fin.val hmm'
          omega
        · simp [tupleOutputPath, tupleVert]
      · by_cases hms : m.1 = s - 1
        · right; apply Fin.ext; simp [tupleOutputPath, tupleVert, hms]
        · exact Or.inl ⟨_, ⟨m, by omega, rfl⟩, Fin.ext rfl⟩

private theorem prod_erase_paramFinset_lfcn {L : ℕ} {n : Fin (L + 1) → ℕ}
    (hn : ∀ l, 0 < n l) (σSq : Fin L → ℝ) (p : OutputPath (lfcnDigraph L n))
    {param : DagParam (lfcnDigraph L n)}
    (hmem : param ∈ OutputPath.paramFinset (lfcnDigraph L n) p) :
    ∏ j ∈ (OutputPath.paramFinset (lfcnDigraph L n) p).erase param, σSq (lfcnParamLayer j) =
      ∏ m ∈ (if p.1.1.1.1 = 0 then Finset.univ
        else Finset.univ.filter (fun m : Fin L ↦ p.1.1.1.1 - 1 ≤ m.1)).erase
          (lfcnParamLayer param), σSq m := by
  have hs : p.1.1.1.1 < L := by
    rcases p.1.2 with hin | hhid
    · have hne : p.1.1.1.1 ≠ L := fun hL ↦ by
        rcases param with e | h
        · rw [OutputPath.paramFinset_def] at hmem
          have hnil : p.2.2.arrows = [] := by
            rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩, w⟩
            have hp2 : v.1.1 = L := (mem_outNeurons_lfcnDigraph L n hn v).mp hv
            have huL : u.1.1 = L := hL
            cases w with
            | nil => exact TauCeti.ArrowWalk.arrows_nil u
            | @cons x _ q ed =>
              have hq : u.1.1 ≤ x.1.1 := layer_le_of_arrowWalk q
              have hed : x.1.1 + 1 = v.1.1 := (lfcnDigraph_adj x v).mp ed.down
              omega
          simp [hnil, hin] at hmem
        · exact notMem_inNeurons_of_mem_hiddenNeurons _ h.2
            ((mem_paramFinset_inr _ p h).mp hmem ▸ hin)
      have := p.1.1.1.2; omega
    · exact ((mem_hiddenNeurons_lfcnDigraph L n hn p.1.1).mp hhid).2
  let f := lfcnOutputPathEquiv L n hn hs ⟨p, rfl⟩
  have hp_eq : p = tupleOutputPath hn hs f := by
    rw [← symm_lfcnOutputPathEquiv_val hn hs]
    exact (Subtype.ext_iff.mp ((lfcnOutputPathEquiv L n hn hs).symm_apply_apply ⟨p, rfl⟩)).symm
  obtain ⟨hinj, himg⟩ := image_lfcnParamLayer_tupleOutputPath hn hs f
  rw [hp_eq] at hmem ⊢
  rw [← Finset.prod_image (hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset param _)))]
  have himg_erase : Finset.image lfcnParamLayer
      ((OutputPath.paramFinset (lfcnDigraph L n) (tupleOutputPath hn hs f)).erase param) =
      (Finset.image lfcnParamLayer
        (OutputPath.paramFinset (lfcnDigraph L n) (tupleOutputPath hn hs f))).erase
          (lfcnParamLayer param) := by
    ext m; simp only [Finset.mem_image, Finset.mem_erase]
    exact ⟨fun ⟨x, ⟨hxne, hxmem⟩, hxm⟩ ↦
        ⟨hxm ▸ fun heq ↦ hxne (hinj hxmem hmem heq), x, hxmem, hxm⟩,
      fun ⟨hmne, x, hxmem, hxm⟩ ↦
        ⟨x, ⟨fun hxeq ↦ hmne (hxm ▸ congrArg lfcnParamLayer hxeq), hxmem⟩, hxm⟩⟩
  rw [himg_erase, himg]; rfl

/-- Closed-form expected path-magnitude diagonal entry for a hidden bias parameter `h` in
transformation-layer `k` (`h.1.1.1 = k + 1`, repairing the lower index to `k + 2`). -/
theorem lfcn_expected_gramDiag_bias (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (σSq : Fin L → ℝ) (k : ℕ) (h : HiddenNeuron (lfcnDigraph L n)) (hh : h.1.1.1 = k + 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam (lfcnDigraph L n) → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ)
    (hVar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = σSq (lfcnParamLayer j)) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    ∫ ω, ((pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω)) (Sum.inr h) (Sum.inr h) ∂μ =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ k + 2 ≤ j.1), (n j : ℝ)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ k + 1 ≤ j.1), σSq j) := by
  intro _
  rw [dag_expected_gramDiag_eq _ (isAcyclic_lfcnDigraph L n) (Sum.inr h) μ Θ hΘ_indep hΘ_sq]
  have hconst : ∀ p ∈ Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
      Sum.inr h ∈ OutputPath.paramFinset (lfcnDigraph L n) p),
      ∏ j ∈ (OutputPath.paramFinset (lfcnDigraph L n) p).erase (Sum.inr h),
        ∫ ω, (Θ j ω) ^ 2 ∂μ = ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ k + 1 ≤ j.1), σSq j := by
    intro p hp; have hmem := (Finset.mem_filter.mp hp).2
    have hlayer : p.1.1.1.1 = k + 1 := ((mem_paramFinset_inr _ p h).mp hmem) ▸ hh
    simp_rw [hVar]; rw [prod_erase_paramFinset_lfcn hn σSq p hmem]
    refine Finset.prod_congr (by
      ext m
      simp only [hlayer, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        lfcnParamLayer_inr, ne_eq, Fin.ext_iff, val_lfcnBiasLayer, hh]
      omega) (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    lfcn_bias_path_count L n hn k h hh, Nat.cast_prod]

/-- Closed-form expected path-magnitude diagonal entry for a weight edge parameter `e` in
transformation-layer `k : Fin L`. -/
theorem lfcn_expected_gramDiag_edge (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (σSq : Fin L → ℝ) (k : Fin L) (e : DagEdge (lfcnDigraph L n)) (he : e.1.1.1.1 = k.1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam (lfcnDigraph L n) → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ)
    (hVar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = σSq (lfcnParamLayer j)) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    ∫ ω, ((pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω)) (Sum.inl e) (Sum.inl e) ∂μ =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), (n j : ℝ)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1), σSq j) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.1 < k.1),
        (∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦
          i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), (n j : ℝ)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 ≤ j.1 ∧ j.1 ≠ k.1), σSq j) := by
  intro _
  rw [dag_expected_gramDiag_eq _ (isAcyclic_lfcnDigraph L n) (Sum.inl e) μ Θ hΘ_indep hΘ_sq]
  let P_all := Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
    Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)
  let P_in := Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
    p.1.1 ∈ inNeurons (lfcnDigraph L n) ∧ Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)
  let P_bias (i : Fin L) := Finset.univ.filter (fun p : OutputPath (lfcnDigraph L n) ↦
    p.1.1.1.1 = i.1 + 1 ∧ Sum.inl e ∈ OutputPath.paramFinset (lfcnDigraph L n) p)
  let I_lt := Finset.univ.filter (fun i : Fin L ↦ i.1 < k.1)
  have hpart : P_all = P_in ∪ I_lt.biUnion P_bias := by
    ext p; simp only [P_all, P_in, P_bias, I_lt, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_inNeurons_lfcnDigraph L n hn]
    refine ⟨fun hmem ↦ ?_, fun h ↦ by rcases h with (⟨_, hmem⟩ | ⟨_, _, _, hmem⟩) <;> exact hmem⟩
    by_cases hp0 : p.1.1.1.1 = 0
    · exact Or.inl ⟨hp0, hmem⟩
    · right
      have hp_hid := p.1.2.resolve_left ((mem_inNeurons_lfcnDigraph L n hn p.1.1).not.mpr hp0)
      have hs : p.1.1.1.1 < L := ((mem_hiddenNeurons_lfcnDigraph L n hn p.1.1).mp hp_hid).2
      let f := lfcnOutputPathEquiv L n hn hs ⟨p, rfl⟩
      have hp_eq : p = tupleOutputPath hn hs f := by
        rw [← symm_lfcnOutputPathEquiv_val hn hs]
        exact (Subtype.ext_iff.mp ((lfcnOutputPathEquiv L n hn hs).symm_apply_apply ⟨p, rfl⟩)).symm
      rw [hp_eq] at hmem
      obtain ⟨he_s, -⟩ := (mem_paramFinset_inl_tupleOutputPath hn hs f e).mp hmem
      exact ⟨⟨p.1.1.1.1 - 1, by omega⟩, by dsimp; omega, ⟨by dsimp; omega, hp_eq ▸ hmem⟩⟩
  have hdisj_top : Disjoint P_in (I_lt.biUnion P_bias) :=
    Finset.disjoint_left.mpr fun p hp_in hp_bi ↦ by
      simp only [P_in, P_bias, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_inNeurons_lfcnDigraph L n hn] at hp_in hp_bi
      obtain ⟨_, _, _, -⟩ := hp_bi; omega
  have hdisj_bi : Set.PairwiseDisjoint (I_lt : Set (Fin L)) P_bias :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [P_bias, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (Fin.ext (by omega))
  rw [show (Finset.univ.filter fun p : OutputPath (lfcnDigraph L n) ↦
      Sum.inl e ∈ p.paramFinset (lfcnDigraph L n)) = P_all from rfl,
    hpart, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_bi]; congr 1
  · have hconst_in : ∀ p ∈ P_in,
        ∏ j ∈ (OutputPath.paramFinset (lfcnDigraph L n) p).erase (Sum.inl e),
          ∫ ω, (Θ j ω) ^ 2 ∂μ = ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1), σSq j := by
      intro p hp; obtain ⟨hpin, hmem⟩ := (Finset.mem_filter.mp hp).2
      have hp0 := (mem_inNeurons_lfcnDigraph L n hn p.1.1).mp hpin
      simp_rw [hVar]; rw [prod_erase_paramFinset_lfcn hn σSq p hmem]
      exact Finset.prod_congr (by ext m; simp [hp0, ne_eq, Fin.ext_iff, he]) (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hconst_in, Finset.sum_const, nsmul_eq_mul,
      lfcn_input_edge_path_count L n hn k e he, Nat.cast_prod]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i.1 < k.1 := (Finset.mem_filter.mp hi).2
    have hconst_b : ∀ p ∈ P_bias i,
        ∏ j ∈ (OutputPath.paramFinset (lfcnDigraph L n) p).erase (Sum.inl e),
          ∫ ω, (Θ j ω) ^ 2 ∂μ =
          ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 ≤ j.1 ∧ j.1 ≠ k.1), σSq j := by
      intro p hp; obtain ⟨hpi, hmem⟩ := (Finset.mem_filter.mp hp).2
      simp_rw [hVar]; rw [prod_erase_paramFinset_lfcn hn σSq p hmem]
      exact Finset.prod_congr (by
        ext m
        simp only [hpi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          lfcnParamLayer_inl, ne_eq, Fin.ext_iff, val_lfcnEdgeLayer, he]
        exact and_comm) (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hconst_b, Finset.sum_const, nsmul_eq_mul,
      lfcn_bias_edge_path_count L n hn k i hik e he, Nat.cast_prod]

/-- Layer-wise variance scale factor `a_k = n_k σ_k^2` for layer `k : Fin L`. -/
noncomputable def lfcnLayerScale {L : ℕ} (n : Fin (L + 1) → ℕ) (σSq : Fin L → ℝ) (k : Fin L) : ℝ :=
  (n k.castSucc : ℝ) * σSq k

lemma lfcnLayerScale_def {L : ℕ} (n : Fin (L + 1) → ℕ) (σSq : Fin L → ℝ) :
    lfcnLayerScale n σSq = fun k : Fin L ↦ (n k.castSucc : ℝ) * σSq k := by rfl

@[simp, grind =] theorem lfcnLayerScale_apply {L : ℕ} (n : Fin (L + 1) → ℕ) (σSq : Fin L → ℝ)
    (k : Fin L) : lfcnLayerScale n σSq k = (n k.castSucc : ℝ) * σSq k := by rfl

private theorem mul_prod_filter_ne {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] {x : α} (hx : P x) (g : α → ℝ) :
    ∏ j ∈ Finset.univ.filter P, g j =
      g x * ∏ j ∈ Finset.univ.filter (fun j ↦ P j ∧ j ≠ x), g j := by
  rw [← Finset.mul_prod_erase _ g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)]
  exact congrArg (g x * ·) (Finset.prod_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl)

private theorem prod_filter_fin_succ_split {L : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hL : P L) (g : Fin (L + 1) → ℝ) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ P j.1), g j =
      g (Fin.last L) * ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ P j.1), g j.castSucc := by
  rw [mul_prod_filter_ne (fun j : Fin (L + 1) ↦ P j.1) (x := Fin.last L) (by simpa using hL) g]
  congr 1
  have himg : Finset.univ.filter (fun j : Fin (L + 1) ↦ P j.1 ∧ j ≠ Fin.last L) =
      (Finset.univ.filter (fun j : Fin L ↦ P j.1)).image Fin.castSucc := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨hPx, hxne⟩ ↦ ⟨⟨x.1, by
        have := x.2; have : x.1 ≠ L := fun h ↦ hxne (Fin.ext h); omega⟩, hPx, Fin.ext rfl⟩,
      fun ⟨j, hPj, hx⟩ ↦ hx ▸ ⟨hPj, Fin.castSucc_ne_last j⟩⟩
  rw [himg, Finset.prod_image fun _ _ _ _ h ↦ Fin.castSucc_injective L h]

/-- Closed-form expected diagonal entry for a hidden bias in layer `k` (`k + 1 < L`) in terms of
`lfcnLayerScale n σSq j = n_j σ_j^2`. -/
theorem lfcn_expected_gramDiag_ak_bias (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (σSq : Fin L → ℝ) (k : ℕ) (hk : k + 1 < L) (h : HiddenNeuron (lfcnDigraph L n))
    (hh : h.1.1.1 = k + 1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam (lfcnDigraph L n) → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ)
    (hVar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = σSq (lfcnParamLayer j)) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    ∫ ω, ((pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω)) (Sum.inr h) (Sum.inr h) ∂μ =
      (n (Fin.last L) : ℝ) * σSq ⟨k + 1, hk⟩ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ k + 2 ≤ j.1), lfcnLayerScale n σSq j := by
  intro _
  rw [lfcn_expected_gramDiag_bias L n hn σSq k h hh μ Θ hΘ_indep hΘ_sq hVar,
    prod_filter_fin_succ_split (fun m ↦ k + 2 ≤ m) (by omega) (fun j ↦ (n j : ℝ)),
    mul_prod_filter_ne (fun j : Fin L ↦ k + 1 ≤ j.1) (x := ⟨k + 1, hk⟩) le_rfl σSq,
    show Finset.univ.filter (fun j : Fin L ↦ k + 1 ≤ j.1 ∧ j ≠ ⟨k + 1, hk⟩) =
      Finset.univ.filter (fun j : Fin L ↦ k + 2 ≤ j.1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega]
  simp_rw [lfcnLayerScale_apply]; rw [Finset.prod_mul_distrib]; ring

/-- Repaired closed-form expected diagonal entry for a weight edge `e` in layer `k` (`k + 1 < L`)
in terms of `lfcnLayerScale n σSq j = n_j σ_j^2`. -/
theorem lfcn_expected_gramDiag_ak_edge (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (σSq : Fin L → ℝ) (k : Fin L) (hk : k.1 + 1 < L)
    (e : DagEdge (lfcnDigraph L n)) (he : e.1.1.1.1 = k.1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam (lfcnDigraph L n) → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ)
    (hVar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = σSq (lfcnParamLayer j)) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    ∫ ω, ((pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω)) (Sum.inl e) (Sum.inl e) ∂μ =
      (n (Fin.last L) : ℝ) * σSq ⟨k.1 + 1, hk⟩ *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1),
          lfcnLayerScale n σSq j) +
      (n (Fin.last L) : ℝ) * σSq ⟨k.1 + 1, hk⟩ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.1 < k.1),
          σSq i * ∏ j ∈ Finset.univ.filter
            (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1),
            lfcnLayerScale n σSq j := by
  intro _; rw [lfcn_expected_gramDiag_edge L n hn σSq k e he μ Θ hΘ_indep hΘ_sq hVar]
  let k1 : Fin L := ⟨k.1 + 1, hk⟩; congr 1
  · rw [prod_filter_fin_succ_split (fun m ↦ m ≠ k.1 ∧ m ≠ k.1 + 1) ⟨by omega, by omega⟩ _,
      mul_prod_filter_ne (fun j : Fin L ↦ j.1 ≠ k.1) (x := k1) (by simp [k1]) σSq,
      show Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1 ∧ j ≠ k1) =
        Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1) by
          ext j; simp [k1, ne_eq, Fin.ext_iff]]
    simp_rw [lfcnLayerScale_apply]; rw [Finset.prod_mul_distrib]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i.1 < k.1 := (Finset.mem_filter.mp hi).2
    rw [prod_filter_fin_succ_split (fun m ↦ i.1 + 1 ≤ m ∧ m ≠ k.1 ∧ m ≠ k.1 + 1)
        ⟨by omega, by omega, by omega⟩ _,
      mul_prod_filter_ne (fun j : Fin L ↦ i.1 ≤ j.1 ∧ j.1 ≠ k.1) (x := i) ⟨le_rfl, hik.ne⟩ σSq,
      show Finset.univ.filter (fun j : Fin L ↦ (i.1 ≤ j.1 ∧ j.1 ≠ k.1) ∧ j ≠ i) =
        Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1) by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          omega,
      mul_prod_filter_ne (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1) (x := k1)
        ⟨by dsimp [k1]; omega, by dsimp [k1]; omega⟩ σSq,
      show Finset.univ.filter (fun j : Fin L ↦ (i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1) ∧ j ≠ k1) =
        Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1) by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, k1]
          omega]
    simp_rw [lfcnLayerScale_apply]; rw [Finset.prod_mul_distrib]; ring

private theorem card_filter_fin_ge (L m : ℕ) :
    (Finset.univ.filter (fun j : Fin L ↦ m ≤ j.1)).card = L - m := by
  by_cases hmL : m ≤ L
  · rw [Finset.card_bij (s := Finset.univ.filter (fun j : Fin L ↦ m ≤ j.1)) (t := Finset.Ico m L)
      (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1⟩, rfl⟩), Nat.card_Ico]
  · rw [Nat.sub_eq_zero_of_le (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; have := j.2; omega

/-- Expected path-magnitude diagonal entry under standard initialization (`n_j σ_j^2 = a`) for a
hidden bias parameter `h` in transformation-layer `k` (`k + 1 < L`). -/
theorem lfcn_expected_standard_init_bias (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (σSq : Fin L → ℝ) (a : ℝ) (ha : ∀ j : Fin L, (n j.castSucc : ℝ) * σSq j = a)
    (k : ℕ) (hk : k + 1 < L) (h : HiddenNeuron (lfcnDigraph L n)) (hh : h.1.1.1 = k + 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam (lfcnDigraph L n) → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ)
    (hVar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = σSq (lfcnParamLayer j)) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    ∫ ω, ((pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω)) (Sum.inr h) (Sum.inr h) ∂μ =
      (n (Fin.last L) : ℝ) / (n ⟨k + 1, Nat.lt_succ_of_lt hk⟩ : ℝ) * a ^ (L - 1 - k) := by
  intro _
  rw [lfcn_expected_gramDiag_ak_bias L n hn σSq k hk h hh μ Θ hΘ_indep hΘ_sq hVar,
    Finset.prod_congr rfl (fun j _ ↦ (lfcnLayerScale_apply n σSq j).trans (ha j)),
    Finset.prod_const, card_filter_fin_ge L (k + 2)]
  have hn_ne : (n ⟨k + 1, Nat.lt_succ_of_lt hk⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn _).ne'
  have ha_k1 := ha ⟨k + 1, hk⟩; dsimp only [Fin.castSucc_mk] at ha_k1
  rw [eq_div_of_mul_eq hn_ne (by linarith : σSq ⟨k + 1, hk⟩ * _ = a),
    show L - 1 - k = L - (k + 2) + 1 by omega, pow_succ']; ring

/-- Expected path-magnitude diagonal entry under standard initialization (`n_j σ_j^2 = a`) for any
weight edge parameter `e` in transformation-layer `k : Fin L`. -/
theorem lfcn_expected_standard_init_edge (L : ℕ) (n : Fin (L + 1) → ℕ) (hn : ∀ l, 0 < n l)
    (σSq : Fin L → ℝ) (a : ℝ) (ha : ∀ j : Fin L, (n j.castSucc : ℝ) * σSq j = a)
    (k : Fin L) (e : DagEdge (lfcnDigraph L n)) (he : e.1.1.1.1 = k.1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Θ : DagParam (lfcnDigraph L n) → Ω → ℝ) (hΘ_indep : iIndepFun Θ μ)
    (hΘ_sq : ∀ j, Integrable (fun ω ↦ (Θ j ω) ^ 2) μ)
    (hVar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = σSq (lfcnParamLayer j)) :
    let _ := fintypeOutputPath (lfcnDigraph L n) (isAcyclic_lfcnDigraph L n)
    ∫ ω, ((pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian (lfcnDigraph L n) (fun j ↦ Θ j ω)) (Sum.inl e) (Sum.inl e) ∂μ =
      (n (Fin.last L) : ℝ) / (n k.succ : ℝ) * a ^ (L - 1) +
      (n (Fin.last L) : ℝ) / (n k.succ : ℝ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1),
          a ^ (L - 1 - j.1) / (n j : ℝ) := by
  intro _; rw [lfcn_expected_gramDiag_edge L n hn σSq k e he μ Θ hΘ_indep hΘ_sq hVar]
  have hnk_ne : (n k.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn k.succ).ne'
  congr 1
  · apply mul_left_cancel₀ hnk_ne
    have hmul_n : (n k.succ : ℝ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), (n j : ℝ)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 ≠ k.1), (n j : ℝ) := by
      rw [mul_prod_filter_ne (fun j : Fin (L + 1) ↦ j.1 ≠ k.1) (x := k.succ) (by simp) _]
      refine congrArg (_ * ·) (Finset.prod_congr (by ext j; simp [ne_eq, Fin.ext_iff])
        fun _ _ ↦ rfl)
    rw [← mul_assoc, hmul_n, prod_filter_fin_succ_split (fun m ↦ m ≠ k.1) k.2.ne' _, mul_assoc,
      ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ ↦ ha j, Finset.prod_const,
      show (Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1)).card = L - 1 by
        rw [show Finset.univ.filter (fun j : Fin L ↦ j.1 ≠ k.1) = Finset.univ.erase k by
          ext j; simp [Fin.ext_iff], Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]]
    field_simp [hnk_ne]
  · have hsum_cast : (∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 < k.1),
        a ^ (L - 1 - j.1) / (n j : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.1 < k.1),
          a ^ (L - 1 - i.1) / (n i.castSucc : ℝ) :=
      Finset.sum_bij (fun j hj ↦ ⟨j.1, lt_trans (Finset.mem_filter.mp hj).2 k.2⟩)
        (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi ↦ ⟨i.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        (fun _ _ ↦ by congr 2)
    rw [hsum_cast, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i.1 < k.1 := (Finset.mem_filter.mp hi).2
    have hni_ne : (n i.castSucc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i.castSucc).ne'
    apply mul_left_cancel₀ hnk_ne
    have hmul_n : (n k.succ : ℝ) *
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (L + 1) ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ k.1 + 1), (n j : ℝ)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1), (n j : ℝ) := by
      rw [mul_prod_filter_ne (fun j : Fin (L + 1) ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1) (x := k.succ)
        ⟨by simp; omega, by simp⟩ _]
      refine congrArg (_ * ·) (Finset.prod_congr (by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_succ]
        omega) fun _ _ ↦ rfl)
    rw [← mul_assoc, hmul_n,
      prod_filter_fin_succ_split (fun m ↦ i.1 + 1 ≤ m ∧ m ≠ k.1) ⟨by omega, k.2.ne'⟩ _,
      mul_prod_filter_ne (fun j : Fin L ↦ i.1 ≤ j.1 ∧ j.1 ≠ k.1) (x := i) ⟨le_rfl, hik.ne⟩ σSq,
      show Finset.univ.filter (fun j : Fin L ↦ (i.1 ≤ j.1 ∧ j.1 ≠ k.1) ∧ j ≠ i) =
        Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1) by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          omega]
    have hcard : (Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1)).card =
        L - 2 - i.1 := by
      let S_ge := Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1)
      have hk_in : k ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
      rw [show Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1) = S_ge.erase k by
          ext j; simp [S_ge, ne_eq, Fin.ext_iff, and_comm],
        Finset.card_erase_of_mem hk_in, card_filter_fin_ge L (i.1 + 1)]; omega
    have hprod_a : (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1),
        (n j.castSucc : ℝ)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1), σSq j) =
        a ^ (L - 2 - i.1) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ ↦ ha j, Finset.prod_const, hcard]
    have hσi : σSq i = a / (n i.castSucc : ℝ) := eq_div_of_mul_eq hni_ne (by linarith [ha i])
    have hexp : a * a ^ (L - 2 - i.1) = a ^ (L - 1 - i.1) := by
      rw [show L - 1 - i.1 = (L - 2 - i.1) + 1 by have := k.2; omega, pow_succ']
    calc
      (n (Fin.last L) : ℝ) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1),
            (n j.castSucc : ℝ)) *
          (σSq i * ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1), σSq j)
        = (n (Fin.last L) : ℝ) * σSq i * ((∏ j ∈ Finset.univ.filter
              (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1), (n j.castSucc : ℝ)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ k.1), σSq j) := by ring
      _ = (n (Fin.last L) : ℝ) * ((a * a ^ (L - 2 - i.1)) / (n i.castSucc : ℝ)) := by
          rw [hσi, hprod_a]; ring
      _ = (n k.succ : ℝ) * ((n (Fin.last L) : ℝ) / (n k.succ : ℝ) *
            (a ^ (L - 1 - i.1) / (n i.castSucc : ℝ))) := by rw [hexp]; field_simp [hnk_ne, hni_ne]

/-- Genuine-carrier counterexample for the bias path-count and expected-diagonal lower index at
`L = 2`, `n = (2, 2, 2)`, `k = 0`, and unit variances on `rademacherProdMeasure`: the true bias
path count and expected diagonal entry equal `2`, whereas starting the width product at `k + 1 = 1`
gives `4 ≠ 2`. -/
theorem counterexample_lfcn_bias_path_count_and_expected_general :
    let G := lfcnDigraph 2 (fun _ ↦ 2)
    let _ := fintypeOutputPath G (isAcyclic_lfcnDigraph 2 (fun _ ↦ 2))
    let μ := rademacherProdMeasure (DagParam G)
    let Θ := rademacherInitParams (ι := DagParam G) (fun _ ↦ 1)
    let h : HiddenNeuron G := ⟨⟨1, ⟨0, by decide⟩⟩,
      (mem_hiddenNeurons_lfcnDigraph 2 (fun _ ↦ 2) (fun _ ↦ by decide) _).mpr
        ⟨by decide, by decide⟩⟩
    iIndepFun Θ μ ∧ (∀ j, ∫ ω, Θ j ω ∂μ = 0) ∧ (∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = 1) ∧
    (Finset.univ.filter (fun p : OutputPath G ↦ Sum.inr h ∈ OutputPath.paramFinset G p)).card = 2 ∧
    (∏ _ ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1), (2 : ℕ)) = 4 ∧
    (Finset.univ.filter (fun p : OutputPath G ↦ Sum.inr h ∈ OutputPath.paramFinset G p)).card ≠
      ∏ _ ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1), 2 ∧
    ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian G (fun j ↦ Θ j ω)) (Sum.inr h) (Sum.inr h) ∂μ = 2 ∧
    ((∏ _ ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1), (2 : ℝ)) *
      (∏ _ ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 + 1 ≤ i.1), (1 : ℝ))) = 4 ∧
    ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian G (fun j ↦ Θ j ω)) (Sum.inr h) (Sum.inr h) ∂μ ≠
      (∏ _ ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1), (2 : ℝ)) *
        (∏ _ ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 + 1 ≤ i.1), (1 : ℝ)) := by
  intro G _ μ Θ h
  have hind : iIndepFun Θ μ := iIndepFun_rademacherInitParams _
  have hvar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = 1 :=
    fun j ↦ integral_sq_rademacherInitParams _ j zero_le_one
  have hcard : (Finset.univ.filter
      (fun p : OutputPath G ↦ Sum.inr h ∈ OutputPath.paramFinset G p)).card = 2 := by
    rw [lfcn_bias_path_count 2 (fun _ ↦ 2) (fun _ ↦ by decide) 0 h rfl]; decide
  have hcard_lit : (∏ _ ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1), (2 : ℕ)) = 4 := by
    decide
  have hexp : ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
      pathLiftJacobian G (fun j ↦ Θ j ω)) (Sum.inr h) (Sum.inr h) ∂μ = 2 := by
    rw [lfcn_expected_gramDiag_bias 2 (fun _ ↦ 2) (fun _ ↦ by decide) (fun _ ↦ 1) 0 h rfl
      μ Θ hind (integrable_sq_rademacherInitParams _) (fun j ↦ hvar j),
      show Finset.univ.filter (fun j : Fin 3 ↦ 0 + 2 ≤ j.1) = {2} by decide, Finset.prod_singleton]
    norm_num
  have hexp_lit : ((∏ _ ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1), (2 : ℝ)) *
      (∏ _ ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 + 1 ≤ i.1), (1 : ℝ))) = 4 := by
    rw [show Finset.univ.filter (fun i : Fin 3 ↦ 0 + 1 ≤ i.1) = {1, 2} by decide]; norm_num
  exact ⟨hind, integral_rademacherInitParams_eq_zero _, hvar, hcard, hcard_lit,
    by rw [hcard, hcard_lit]; decide, hexp, hexp_lit, by rw [hexp, hexp_lit]; norm_num⟩

/-- Genuine-carrier counterexample for the un-excluded `j = k + 1` factor in the `a_k` edge
formula at `L = 3`, `n = (2, 2, 2, 2)`, `k = 1`, and `σSq = 1` (`a_j = 2`) on
`rademacherProdMeasure`: the true expected edge diagonal equals `6` (`4 + 2`), whereas omitting
`j ≠ k + 1` in the bias-sum product gives `8` (`4 + 4 ≠ 6`). -/
theorem counterexample_lfcn_expected_ak_edge :
    let G := lfcnDigraph 3 (fun _ ↦ 2)
    let _ := fintypeOutputPath G (isAcyclic_lfcnDigraph 3 (fun _ ↦ 2))
    let μ := rademacherProdMeasure (DagParam G)
    let Θ := rademacherInitParams (ι := DagParam G) (fun _ ↦ 1)
    let e : DagEdge G := ⟨(⟨1, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩), (lfcnDigraph_adj _ _).mpr rfl⟩
    iIndepFun Θ μ ∧ (∀ j, ∫ ω, Θ j ω ∂μ = 0) ∧ (∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = 1) ∧
    ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian G (fun j ↦ Θ j ω)) (Sum.inl e) (Sum.inl e) ∂μ = 6 ∧
    ((2 : ℝ) * 1 * (∏ _ ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≠ 1 ∧ j.1 ≠ 2), (2 : ℝ)) +
      (2 : ℝ) * 1 * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.1 < 1),
        (1 : ℝ) *
          ∏ _ ∈ Finset.univ.filter (fun j : Fin 3 ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ 1), (2 : ℝ)) = 8 ∧
    ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
        pathLiftJacobian G (fun j ↦ Θ j ω)) (Sum.inl e) (Sum.inl e) ∂μ ≠
      (2 : ℝ) * 1 * (∏ _ ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≠ 1 ∧ j.1 ≠ 2), (2 : ℝ)) +
        (2 : ℝ) * 1 * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.1 < 1),
          (1 : ℝ) *
            ∏ _ ∈ Finset.univ.filter (fun j : Fin 3 ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ 1), (2 : ℝ) := by
  intro G _ μ Θ e
  have hind : iIndepFun Θ μ := iIndepFun_rademacherInitParams _
  have hvar : ∀ j, ∫ ω, (Θ j ω) ^ 2 ∂μ = 1 :=
    fun j ↦ integral_sq_rademacherInitParams _ j zero_le_one
  have hexp : ∫ ω, ((pathLiftJacobian G (fun j ↦ Θ j ω))ᵀ *
      pathLiftJacobian G (fun j ↦ Θ j ω)) (Sum.inl e) (Sum.inl e) ∂μ = 6 := by
    rw [lfcn_expected_standard_init_edge 3 (fun _ ↦ 2) (fun _ ↦ by decide) (fun _ ↦ 1) 2
      (fun _ ↦ by norm_num) 1 e rfl μ Θ hind (integrable_sq_rademacherInitParams _)
      (fun j ↦ hvar j),
      show Finset.univ.filter (fun j : Fin 4 ↦ j.1 < (1 : Fin 3).1) = {0} by decide,
      Finset.sum_singleton]; norm_num
  have hlit : ((2 : ℝ) * 1 *
      (∏ _ ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≠ 1 ∧ j.1 ≠ 2), (2 : ℝ)) +
      (2 : ℝ) * 1 * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.1 < 1),
        (1 : ℝ) *
          ∏ _ ∈ Finset.univ.filter (fun j : Fin 3 ↦ i.1 + 1 ≤ j.1 ∧ j.1 ≠ 1), (2 : ℝ)) = 8 := by
    rw [show Finset.univ.filter (fun j : Fin 3 ↦ j.1 ≠ 1 ∧ j.1 ≠ 2) = {0} by decide,
      show Finset.univ.filter (fun i : Fin 3 ↦ i.1 < 1) = {0} by decide, Finset.prod_singleton,
      Finset.sum_singleton,
      show Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3).1 + 1 ≤ j.1 ∧ j.1 ≠ 1) = {2} by decide,
      Finset.prod_singleton]; norm_num
  exact ⟨hind, integral_rademacherInitParams_eq_zero _, hvar, hexp, hlit,
    by rw [hexp, hlit]; norm_num⟩

end ClosedFormExpectations

end Papers.arxiv_2602_19799
