module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2607_06082.RandomColoring

/-!
# Erdős–Rényi Random $r$-Uniform Hypergraph $G^r(n, p)$

This module defines the cylinder $\sigma$-algebra on `Hypergraph V` (scoped to
`Papers.arxiv_2607_06082`) and the Erdős–Rényi random $r$-uniform hypergraph measure
`binomialRandomUniform r n p`, establishing its support concentration, disjoint-block avoidance
product formula, vertex-degree binomial law `Bin((n - 1).choose (r - 1), p)`, maximum-degree
Chernoff tail bound, and the $r = 2$ specialization matching `SimpleGraph.binomialRandom`.

## Main declarations

- `Papers.arxiv_2607_06082.instMeasurableSpaceHypergraph`,
  `Papers.arxiv_2607_06082.instDiscreteMeasurableSpaceHypergraph`: scoped measurable-space
  instances on `Hypergraph V`.
- `Papers.arxiv_2607_06082.binomialRandomUniform`,
  `Papers.arxiv_2607_06082.ae_binomialRandomUniform`,
  `Papers.arxiv_2607_06082.binomialRandomUniform_real_support`,
  `Papers.arxiv_2607_06082.binomialRandomUniform_real_subset_edgeSet`,
  `Papers.arxiv_2607_06082.binomialRandomUniform_real_forall_not_subset_edgeSet`: random
  $r$-uniform hypergraph $G^r(n, p)$ and disjoint hyperedge-block avoidance probabilities.
- `Papers.arxiv_2607_06082.hasLaw_degree_binomialRandomUniform`,
  `Papers.arxiv_2607_06082.one_div_choose_le_div_pow`,
  `Papers.arxiv_2607_06082.binomialRandomUniform_real_maxDegree_gt_le_inv_choose`,
  `Papers.arxiv_2607_06082.binomialRandomUniform_real_maxDegree_gt_le`,
  `Papers.arxiv_2607_06082.map_toUniformHypergraph_binomialRandom`: degree law, maximum-degree
  Chernoff tail bound, and $r = 2$ graph specialization.

## Source correspondence

`submission_arxiv2026.tex` (`arXiv:2607.06082v1`, Sec. 3.2): `binomialRandomUniform`,
`binomialRandomUniform_real_forall_not_subset_edgeSet`, `hasLaw_degree_binomialRandomUniform`,
`binomialRandomUniform_real_maxDegree_gt_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06082

open Finset Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### 4. Measurable space on hypergraphs and Erdős–Rényi random $r$-uniform hypergraph -/

section MeasurableHypergraph

/-- The cylinder $\sigma$-algebra on `Hypergraph V`, pulled back along `H ↦ (V(H), E(H))`. -/
scoped instance instMeasurableSpaceHypergraph {V : Type*} : MeasurableSpace (Hypergraph V) :=
  MeasurableSpace.comap (fun H ↦ (V(H), E(H))) inferInstance

/-- A `Hypergraph V`-valued map is measurable iff its vertex-set and edge-set projections are
measurable. -/
lemma measurable_iff {Ω V : Type*} [MeasurableSpace Ω] {f : Ω → Hypergraph V} :
    Measurable f ↔ Measurable (fun ω ↦ V(f ω)) ∧ Measurable (fun ω ↦ E(f ω)) := by
  rw [measurable_comap_iff]
  change Measurable (fun ω ↦ (V(f ω), E(f ω))) ↔ _
  exact ⟨fun h ↦ ⟨measurable_fst.comp h, measurable_snd.comp h⟩, fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

/-- The vertex-set projection `H ↦ V(H)` is measurable on `Hypergraph V`. -/
theorem measurable_vertexSet {V : Type*} : Measurable (fun H : Hypergraph V ↦ V(H)) :=
  (measurable_iff.mp measurable_id).1

/-- The hyperedge-set projection `H ↦ E(H)` is measurable on `Hypergraph V`. -/
theorem measurable_edgeSet {V : Type*} : Measurable (fun H : Hypergraph V ↦ E(H)) :=
  (measurable_iff.mp measurable_id).2

/-- Forming the spanning subhypergraph `H.spanningSub S` is measurable in `S : Set (Set V)`. -/
theorem measurable_spanningSub {V : Type*} (H : Hypergraph V) : Measurable H.spanningSub := by
  rw [measurable_iff]
  exact ⟨measurable_const, measurable_id.inter measurable_const⟩

/-- On a finite vertex type `V`, the cylinder $\sigma$-algebra on `Hypergraph V` is discrete. -/
scoped instance instDiscreteMeasurableSpaceHypergraph {V : Type*} [Finite V] :
    DiscreteMeasurableSpace (Hypergraph V) where
  forall_measurableSet s := by
    let φ : Hypergraph V → Set V × Set (Set V) := fun H ↦ (V(H), E(H))
    have hφ_inj : Function.Injective φ := fun H₁ H₂ h ↦
      Hypergraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hpre : s = φ ⁻¹' (φ '' s) := (Set.preimage_image_eq s hφ_inj).symm
    exact hpre ▸ ⟨φ '' s, MeasurableSet.of_discrete, rfl⟩

end MeasurableHypergraph

section BinomialRandomUniform

/-- The Erdős–Rényi random $r$-uniform hypergraph $G^r(n, p)$ on `Fin n`, obtained by keeping each
$r$-element subset of `Fin n` independently with probability `p`. -/
noncomputable def binomialRandomUniform (r n : ℕ) (p : unitInterval) :
    Measure (Hypergraph (Fin n)) :=
  setBer(E((TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph), p).map
    ((TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph.spanningSub)

/-- Definitional unfolding of `binomialRandomUniform`. -/
lemma binomialRandomUniform_def (r n : ℕ) (p : unitInterval) :
    binomialRandomUniform r n p =
      setBer(E((TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph), p).map
        ((TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph.spanningSub) := (rfl)

/-- `binomialRandomUniform r n p` is a probability measure. -/
instance instIsProbabilityMeasureBinomialRandomUniform (r n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (binomialRandomUniform r n p) := by
  rw [binomialRandomUniform_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_spanningSub _).aemeasurable).mpr
    inferInstance

/-- Almost every realization of `binomialRandomUniform r n p` is a spanning $r$-uniform
subhypergraph of `(TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph`. -/
theorem ae_binomialRandomUniform (r n : ℕ) (p : unitInterval) :
    ∀ᵐ H ∂binomialRandomUniform r n p,
      V(H) = Set.univ ∧
      H.IsSubhypergraph (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph ∧
      H.IsUniform r := by
  let K := (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph
  rw [binomialRandomUniform_def, ae_map_iff (measurable_spanningSub K).aemeasurable
    MeasurableSet.of_discrete]
  filter_upwards with S
  refine ⟨by rw [spanningSub_vertexSet, TauCeti.UniformHypergraph.toHypergraph_vertexSet],
    isSubhypergraph_spanningSub K S, fun e he ↦ ?_⟩
  exact TauCeti.UniformHypergraph.isUniform_toHypergraph _ e he.2

/-- Support concentration of `binomialRandomUniform r n p` on spanning $r$-uniform subhypergraphs
of the complete $r$-uniform hypergraph. -/
theorem binomialRandomUniform_real_support (r n : ℕ) (p : unitInterval) :
    (binomialRandomUniform r n p).real
        {H | V(H) = Set.univ ∧
          H.IsSubhypergraph (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph ∧
          H.IsUniform r} = 1 := by
  let S : Set (Hypergraph (Fin n)) :=
    {H | V(H) = Set.univ ∧
      H.IsSubhypergraph (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph ∧
      H.IsUniform r}
  have hcompl : binomialRandomUniform r n p Sᶜ = 0 :=
    ae_iff.mp (ae_binomialRandomUniform r n p)
  have hreal_compl : (binomialRandomUniform r n p).real Sᶜ = 0 := by
    rw [measureReal_def, hcompl, ENNReal.toReal_zero]
  have h1 := probReal_compl_eq_one_sub (μ := binomialRandomUniform r n p)
    (s := S) MeasurableSet.of_discrete
  linarith

/-- Exact inclusion probability for a finite set `B` of $r$-element hyperedges in
`binomialRandomUniform r n p`: `P(B ⊆ E(H)) = p ^ #B`. -/
theorem binomialRandomUniform_real_subset_edgeSet (r n : ℕ) (p : unitInterval)
    {B : Finset (Set (Fin n))}
    (hB : (B : Set (Set (Fin n))) ⊆
      E((TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph)) :
    (binomialRandomUniform r n p).real {H | (B : Set (Set (Fin n))) ⊆ E(H)} = (p : ℝ) ^ #B := by
  let K := (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph
  rw [binomialRandomUniform_def, measureReal_def,
    Measure.map_apply (measurable_spanningSub K) MeasurableSet.of_discrete, ← measureReal_def]
  have hpre : K.spanningSub ⁻¹' {H | (B : Set (Set (Fin n))) ⊆ E(H)} =
      {S : Set (Set (Fin n)) | (B : Set (Set (Fin n))) ⊆ S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, spanningSub_edgeSet, Set.subset_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB⟩⟩
  rw [hpre, setBernoulli_real_subset_finset p hB]

private lemma setBernoulli_real_forall_not_subset {ι κ : Type*} {u : Set ι} (p : unitInterval)
    (Q : Finset κ) (T : κ → Finset ι) (hdisj : (Q : Set κ).PairwiseDisjoint T)
    (hT : ∀ q ∈ Q, (T q : Set ι) ⊆ u) :
    (setBer(u, p)).real {S : Set ι | ∀ q ∈ Q, ¬ (T q : Set ι) ⊆ S} =
      ∏ q ∈ Q, (1 - (p : ℝ) ^ #(T q)) := by
  classical
  induction Q using Finset.induction with
  | empty =>
    simp [probReal_univ]
  | @insert a Q' ha ih =>
    have hdisj' : (Q' : Set κ).PairwiseDisjoint T :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a Q'))
    have hT' : ∀ q ∈ Q', (T q : Set ι) ⊆ u := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hTa : (T a : Set ι) ⊆ u := hT a (Finset.mem_insert_self a Q')
    let v₁ : Set ι := (T a : Set ι)
    let v₂ : Set ι := ⋃ q ∈ Q', (T q : Set ι)
    have hv : Disjoint v₁ v₂ := by
      refine Set.disjoint_iUnion₂_right.mpr fun q hq ↦ ?_
      have hne : a ≠ q := fun h ↦ ha (h ▸ hq)
      exact Finset.disjoint_coe.mpr
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a Q'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hq)) hne)
    have hind := indepFun_inter_setBernoulli u p hv
    let E₁ : Set (Set ι) := {S : Set ι | ¬ (T a : Set ι) ⊆ S}
    let E₂ : Set (Set ι) := {S : Set ι | ∀ q ∈ Q', ¬ (T q : Set ι) ⊆ S}
    have hm₁ : MeasurableSet E₁ := (measurableSet_subset_finset (T a)).compl
    have hm₂ : MeasurableSet E₂ := by
      have heq : E₂ = ⋂ q ∈ Q', ({S : Set ι | (T q : Set ι) ⊆ S})ᶜ := by ext S; simp [E₂]
      rw [heq]
      exact Q'.measurableSet_biInter fun q _ ↦ (measurableSet_subset_finset (T q)).compl
    have hpre₁ : (fun S : Set ι ↦ S ∩ v₁) ⁻¹' E₁ = E₁ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₁, v₁, Set.subset_inter_iff,
        Set.Subset.rfl, and_true]
    have hpre₂ : (fun S : Set ι ↦ S ∩ v₂) ⁻¹' E₂ = E₂ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₂, Set.subset_inter_iff]
      refine forall₂_congr fun q hq ↦ ?_
      have hsub : (T q : Set ι) ⊆ v₂ := fun x hx ↦ Set.mem_iUnion₂.mpr ⟨q, hq, hx⟩
      simp [hsub]
    have hinter : {S : Set ι | ∀ q ∈ insert a Q', ¬ (T q : Set ι) ⊆ S} = E₁ ∩ E₂ := by
      ext S
      simp [E₁, E₂]
    have hmul : (setBer(u, p)).real (E₁ ∩ E₂) =
        (setBer(u, p)).real E₁ * (setBer(u, p)).real E₂ := by
      have hm := hind.measure_inter_preimage_eq_mul E₁ E₂ hm₁ hm₂
      rw [hpre₁, hpre₂] at hm
      rw [measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hE₁ : (setBer(u, p)).real E₁ = 1 - (p : ℝ) ^ #(T a) := by
      change (setBer(u, p)).real ({S : Set ι | (T a : Set ι) ⊆ S})ᶜ = _
      rw [probReal_compl_eq_one_sub (measurableSet_subset_finset (T a)),
        setBernoulli_real_subset_finset p hTa]
    rw [hinter, hmul, hE₁, ih hdisj' hT', Finset.prod_insert ha]

/-- **Disjoint hyperedge-block avoidance product**: if `(T q)_{q ∈ Q}` is a pairwise disjoint
family of `k`-element sets of $r$-element hyperedges on `Fin n`, then the probability that
`binomialRandomUniform r n p` contains none of the blocks `T q` equals `(1 - p ^ k) ^ #Q`. -/
theorem binomialRandomUniform_real_forall_not_subset_edgeSet {κ : Type*} (r n k : ℕ)
    (p : unitInterval) {Q : Finset κ} {T : κ → Finset (Set (Fin n))}
    (hdisj : (Q : Set κ).PairwiseDisjoint T)
    (hT : ∀ q ∈ Q,
      (T q : Set (Set (Fin n))) ⊆
        E((TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph) ∧ #(T q) = k) :
    (binomialRandomUniform r n p).real
        {H | ∀ q ∈ Q, ¬ (T q : Set (Set (Fin n))) ⊆ E(H)} =
      (1 - (p : ℝ) ^ k) ^ #Q := by
  let K := (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph
  rw [binomialRandomUniform_def, measureReal_def,
    Measure.map_apply (measurable_spanningSub K) MeasurableSet.of_discrete, ← measureReal_def]
  have hpre : K.spanningSub ⁻¹' {H | ∀ q ∈ Q, ¬ (T q : Set (Set (Fin n))) ⊆ E(H)} =
      {S : Set (Set (Fin n)) | ∀ q ∈ Q, ¬ (T q : Set (Set (Fin n))) ⊆ S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, spanningSub_edgeSet, Set.subset_inter_iff]
    exact forall₂_congr fun q hq ↦
      not_congr (and_iff_left (hT q hq).1)
  rw [hpre, setBernoulli_real_forall_not_subset p Q T hdisj (fun q hq ↦ (hT q hq).1)]
  rw [Finset.prod_congr rfl fun q hq ↦ by rw [(hT q hq).2], Finset.prod_const]

/-- **Vertex-degree binomial law in $G^r(n, p)$**: for `1 ≤ r` and any vertex `v : Fin n` (which
entails `1 ≤ n`), the degree `H ↦ H.degree v` under `binomialRandomUniform r n p` follows
`Bin((n - 1).choose (r - 1), p)`. -/
theorem hasLaw_degree_binomialRandomUniform {r n : ℕ} (hr : 1 ≤ r) (p : unitInterval)
    (v : Fin n) :
    HasLaw (fun H ↦ H.degree v) Bin((n - 1).choose (r - 1), p) (binomialRandomUniform r n p) := by
  classical
  let K := (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph
  let f : Finset (Fin n) → Set (Fin n) := fun s ↦ ((insert v s : Finset (Fin n)) : Set (Fin n))
  let P : Finset (Finset (Fin n)) := (Finset.univ.erase v).powersetCard (r - 1)
  let T : Finset (Set (Fin n)) := P.image f
  have hf_inj : Set.InjOn f (P : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hv₁ : v ∉ s₁ := fun hv ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs₁).1 hv)).1 rfl
    have hv₂ : v ∉ s₂ := fun hv ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs₂).1 hv)).1 rfl
    have hins : insert v s₁ = insert v s₂ := Finset.coe_injective heq
    calc
      s₁ = (insert v s₁).erase v := (Finset.erase_insert hv₁).symm
      _ = (insert v s₂).erase v := by rw [hins]
      _ = s₂ := Finset.erase_insert hv₂
  have hT_card : #T = (n - 1).choose (r - 1) := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hT_eq : (T : Set (Set (Fin n))) = K.incEdges v := by
    ext e
    simp only [T, Finset.mem_coe, Finset.mem_image, P, Finset.mem_powersetCard, mem_incEdges_iff,
      K, TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      TauCeti.UniformHypergraph.mem_edges_complete, f]
    constructor
    · rintro ⟨s, ⟨hsub, hscard⟩, rfl⟩
      have hvs : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (hsub hv)).1 rfl
      refine ⟨⟨insert v s, ?_, rfl⟩, Finset.mem_coe.mpr (Finset.mem_insert_self v s)⟩
      rw [Finset.card_insert_of_notMem hvs, hscard]
      omega
    · rintro ⟨⟨g, hgcard, rfl⟩, hv⟩
      have hvg : v ∈ g := Finset.mem_coe.mp hv
      refine ⟨g.erase v, ⟨?_, ?_⟩, ?_⟩
      · intro u hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ u⟩
      · rw [Finset.card_erase_of_mem hvg, hgcard]
      · rw [Finset.insert_erase hvg]
  have hT_sub : (T : Set (Set (Fin n))) ⊆ E(K) := hT_eq ▸ K.incEdges_subset_edgeSet v
  have hlaw := hasLaw_ncard_inter_setBernoulli (u := E(K)) p hT_sub
  rw [hT_card] at hlaw
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [binomialRandomUniform_def, Measure.map_map Measurable.of_discrete (measurable_spanningSub K)]
  have hcomp : (fun H : Hypergraph (Fin n) ↦ H.degree v) ∘ K.spanningSub =
      fun S : Set (Set (Fin n)) ↦ (S ∩ (T : Set (Set (Fin n)))).ncard := by
    ext S
    change (K.spanningSub S).degree v = (S ∩ (T : Set (Set (Fin n)))).ncard
    rw [degree_def, hT_eq]
    congr 1
    ext e
    simp only [mem_incEdges_iff, spanningSub_edgeSet, Set.mem_inter_iff]
    tauto
  rw [hcomp, hlaw.map_eq]

/-- Elementary binomial tail comparison: for `2 ≤ r ≤ n`,
`1 / ((n - 1).choose (r - 1)) ≤ ((r - 1) / (n - 1)) ^ (r - 1)`. -/
theorem one_div_choose_le_div_pow {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    1 / (((n - 1).choose (r - 1) : ℕ) : ℝ) ≤ (((r : ℝ) - 1) / ((n : ℝ) - 1)) ^ (r - 1) := by
  set N : ℕ := n - 1
  set k : ℕ := r - 1
  have hk_pos : 0 < k := by omega
  have hkN : k ≤ N := by omega
  have hN_pos : 0 < N := lt_of_lt_of_le hk_pos hkN
  have hnat_mul : N ^ k * k.factorial ≤ k ^ k * N.descFactorial k := by
    have hNk : N ^ k = ∏ _ ∈ Finset.range k, N := by simp
    have hkk : k ^ k = ∏ _ ∈ Finset.range k, k := by simp
    rw [hNk, hkk, Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_self k,
      Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc
      N * (k - i) = N * k - N * i := Nat.mul_sub N k i
      _ ≤ N * k - k * i := Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkN) (N * k)
      _ = k * N - k * i := by rw [mul_comm N k]
      _ = k * (N - i) := (Nat.mul_sub k N i).symm
  have hnat : N ^ k ≤ k ^ k * N.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hnat_mul
    have hrew : k ^ k * (k.factorial * N.choose k) = (k ^ k * N.choose k) * k.factorial := by ring
    rw [hrew] at hnat_mul
    exact Nat.le_of_mul_le_mul_right hnat_mul (Nat.factorial_pos k)
  have hreal : (N : ℝ) ^ k ≤ (k : ℝ) ^ k * (N.choose k : ℝ) := by exact_mod_cast hnat
  have hchoose_pos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hN_cast : (N : ℝ) = (n : ℝ) - 1 := by
    rw [show N = n - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hk_cast : (k : ℝ) = (r : ℝ) - 1 := by
    rw [show k = r - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [← hN_cast, ← hk_cast, div_pow, div_le_div_iff₀ hchoose_pos (by positivity)]
  linarith

/-- **Maximum-degree Chernoff tail bound in $G^r(n, p)$ (reciprocal degree form)**: for `2 ≤ r ≤ n`,
`D = (n - 1).choose (r - 1)`, `0 < d`, `s = √(2 d ln (D n))`, and `p : unitInterval` with
`p = (d - s) / D`, the event `d < H.maxDegree` has real probability at most `1 / D`. -/
theorem binomialRandomUniform_real_maxDegree_gt_le_inv_choose {r n d : ℕ} (hr : 2 ≤ r)
    (hrn : r ≤ n) (hd : 0 < d) {p : unitInterval}
    (hp : (p : ℝ) =
      ((d : ℝ) - Real.sqrt (2 * (d : ℝ) * Real.log ((((n - 1).choose (r - 1) : ℕ) : ℝ) * n))) /
        (((n - 1).choose (r - 1) : ℕ) : ℝ)) :
    (binomialRandomUniform r n p).real {H | d < H.maxDegree} ≤
      1 / (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
  set D : ℕ := (n - 1).choose (r - 1)
  set s : ℝ := Real.sqrt (2 * (d : ℝ) * Real.log ((D : ℝ) * (n : ℝ)))
  have hD_pos_nat : 0 < D := Nat.choose_pos (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDn_ge_one : (1 : ℝ) ≤ (D : ℝ) * (n : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos_nat
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log ((D : ℝ) * (n : ℝ)) := Real.log_nonneg hDn_ge_one
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 * (d : ℝ) * Real.log ((D : ℝ) * (n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hDp_eq : (D : ℝ) * (p : ℝ) = (d : ℝ) - s := by
    rw [hp]
    field_simp [hD_pos.ne']
  have hs_le_d : s ≤ (d : ℝ) := by
    have hDp_nonneg : 0 ≤ (D : ℝ) * (p : ℝ) := mul_nonneg hD_pos.le (unitInterval.nonneg p)
    linarith
  have hsub : {H : Hypergraph (Fin n) | d < H.maxDegree} ⊆
      ⋃ v : Fin n, {H : Hypergraph (Fin n) | (d : ℝ) ≤ (H.degree v : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, maxDegree_def] at hH
    have hneV : V(H).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.image_empty, csSup_empty] at hH
      exact Nat.not_lt_zero d hH
    have hnotle : ¬ ∀ k ∈ H.degree '' V(H), k ≤ d := fun hle ↦
      not_le_of_gt hH (csSup_le (hneV.image H.degree) hle)
    push Not at hnotle
    obtain ⟨_, ⟨v, _, rfl⟩, hv⟩ := hnotle
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr hv.le)⟩
  have hunion : (binomialRandomUniform r n p).real {H | d < H.maxDegree} ≤
      (n : ℝ) * Bin(D, p).real {k : ℕ | (d : ℝ) ≤ (k : ℝ)} := by
    calc
      (binomialRandomUniform r n p).real {H | d < H.maxDegree}
        ≤ ∑ v : Fin n, (binomialRandomUniform r n p).real {H | (d : ℝ) ≤ (H.degree v : ℝ)} :=
          (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      _ = ∑ _ : Fin n, Bin(D, p).real {k : ℕ | (d : ℝ) ≤ (k : ℝ)} := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          exact (hasLaw_degree_binomialRandomUniform (by omega) p v).measureReal_eq
            (p := fun k : ℕ ↦ (d : ℝ) ≤ (k : ℝ)) .of_discrete
      _ = (n : ℝ) * Bin(D, p).real {k : ℕ | (d : ℝ) ≤ (k : ℝ)} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hch : Bin(D, p).real {k : ℕ | (d : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-s ^ 2 / (2 * ((D : ℝ) * (p : ℝ) + s / 3))) := by
    have hset : {k : ℕ | (d : ℝ) ≤ (k : ℝ)} = {k : ℕ | (D : ℝ) * (p : ℝ) + s ≤ (k : ℝ)} := by
      ext k; simp [hDp_eq]
    rw [hset]
    exact binomial_real_ge_add_le_exp D p hs_nonneg
  have hexp_le : Real.exp (-s ^ 2 / (2 * ((D : ℝ) * (p : ℝ) + s / 3))) ≤
      Real.exp (-s ^ 2 / (2 * (d : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < 2 * ((D : ℝ) * (p : ℝ) + s / 3) := by linarith
    have hden_le : 2 * ((D : ℝ) * (p : ℝ) + s / 3) ≤ 2 * (d : ℝ) := by linarith
    have hdiv : s ^ 2 / (2 * (d : ℝ)) ≤ s ^ 2 / (2 * ((D : ℝ) * (p : ℝ) + s / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg s) hden_pos hden_le
    have h1 : -s ^ 2 / (2 * ((D : ℝ) * (p : ℝ) + s / 3)) =
        -(s ^ 2 / (2 * ((D : ℝ) * (p : ℝ) + s / 3))) := by ring
    have h2 : -s ^ 2 / (2 * (d : ℝ)) = -(s ^ 2 / (2 * (d : ℝ))) := by ring
    linarith
  have hexp_eq : (n : ℝ) * Real.exp (-s ^ 2 / (2 * (d : ℝ))) = 1 / (D : ℝ) := by
    have harg : -s ^ 2 / (2 * (d : ℝ)) = -Real.log ((D : ℝ) * (n : ℝ)) := by
      rw [hs_sq]
      field_simp [hd_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (mul_pos hD_pos hn_pos)]
    field_simp [hD_pos.ne', hn_pos.ne']
  calc
    (binomialRandomUniform r n p).real {H | d < H.maxDegree}
      ≤ (n : ℝ) * Bin(D, p).real {k : ℕ | (d : ℝ) ≤ (k : ℝ)} := hunion
    _ ≤ (n : ℝ) * Real.exp (-s ^ 2 / (2 * ((D : ℝ) * (p : ℝ) + s / 3))) :=
      mul_le_mul_of_nonneg_left hch hn_pos.le
    _ ≤ (n : ℝ) * Real.exp (-s ^ 2 / (2 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp_le hn_pos.le
    _ = 1 / (D : ℝ) := hexp_eq

/-- **Maximum-degree Chernoff tail bound in $G^r(n, p)$ (power-ratio form)**: for `2 ≤ r ≤ n`,
`D = (n - 1).choose (r - 1)`, `0 < d`, `s = √(2 d ln (D n))`, and `p : unitInterval` with
`p = (d - s) / D`, `(binomialRandomUniform r n p).real {H | d < H.maxDegree} ≤
((r - 1) / (n - 1)) ^ (r - 1)`. -/
theorem binomialRandomUniform_real_maxDegree_gt_le {r n d : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (hd : 0 < d) {p : unitInterval}
    (hp : (p : ℝ) =
      ((d : ℝ) - Real.sqrt (2 * (d : ℝ) * Real.log ((((n - 1).choose (r - 1) : ℕ) : ℝ) * n))) /
        (((n - 1).choose (r - 1) : ℕ) : ℝ)) :
    (binomialRandomUniform r n p).real {H | d < H.maxDegree} ≤
      (((r : ℝ) - 1) / ((n : ℝ) - 1)) ^ (r - 1) :=
  (binomialRandomUniform_real_maxDegree_gt_le_inv_choose hr hrn hd hp).trans
    (one_div_choose_le_div_pow hr hrn)

/-- **Graph specialization (`r = 2`)**: pushing Mathlib's binomial random graph
`SimpleGraph.binomialRandom (Fin n) p` forward along `G ↦ G.toUniformHypergraph.toHypergraph`
recovers `binomialRandomUniform 2 n p`. -/
theorem map_toUniformHypergraph_binomialRandom (n : ℕ) (p : unitInterval) :
    (SimpleGraph.binomialRandom (Fin n) p).map
        (fun G ↦ (@SimpleGraph.toUniformHypergraph (Fin n) _ _ G
          (Classical.decRel G.Adj)).toHypergraph) =
      binomialRandomUniform 2 n p := by
  classical
  let toHyp : SimpleGraph (Fin n) → Hypergraph (Fin n) :=
    fun G ↦ (@SimpleGraph.toUniformHypergraph (Fin n) _ _ G (Classical.decRel G.Adj)).toHypergraph
  let K₂ := (TauCeti.UniformHypergraph.complete 2 (Fin n)).toHypergraph
  let pairSet : Sym2 (Fin n) → Set (Fin n) := fun e ↦ {x : Fin n | x ∈ e}
  have hpair_inj : Function.Injective pairSet := by
    intro e₁ e₂ heq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hmem : ∀ x : Fin n, x ∈ s(a, b) ↔ x ∈ s(c, d) := fun x ↦ by
      have hx : x ∈ pairSet s(a, b) ↔ x ∈ pairSet s(c, d) := by rw [heq]
      exact hx
    have ha : a = c ∨ a = d := Sym2.mem_iff.mp ((hmem a).mp (Sym2.mem_mk_left a b))
    have hb : b = c ∨ b = d := Sym2.mem_iff.mp ((hmem b).mp (Sym2.mem_mk_right a b))
    have hc : c = a ∨ c = b := Sym2.mem_iff.mp ((hmem c).mpr (Sym2.mem_mk_left c d))
    have hd : d = a ∨ d = b := Sym2.mem_iff.mp ((hmem d).mpr (Sym2.mem_mk_right c d))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hd with rfl | rfl <;> simp
    · rfl
    · exact Sym2.eq_swap
    · rcases hc with rfl | rfl <;> simp
  have himg : pairSet '' (Sym2.diagSetᶜ : Set (Sym2 (Fin n))) = E(K₂) := by
    ext A
    simp only [Set.mem_image, Set.mem_compl_iff, Sym2.mem_diagSet, K₂,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      TauCeti.UniformHypergraph.mem_edges_complete]
    constructor
    · rintro ⟨e, hnd, rfl⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
      ext x
      simp [pairSet]
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hf
      refine ⟨s(a, b), ?_, ?_⟩
      · simpa [Sym2.mk_isDiag_iff] using hab
      · ext x
        simp [pairSet]
  have hmeas_toHyp : Measurable toHyp := by
    rw [measurable_iff]
    refine ⟨?_, Measurable.of_mem fun A ↦ ?_⟩
    · have hV : (fun G : SimpleGraph (Fin n) ↦ V(toHyp G)) = fun _ ↦ Set.univ := by
        ext G x
        simp [toHyp, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
      rw [hV]
      exact measurable_const
    · by_cases hA : ∃ a b : Fin n, a ≠ b ∧ ({a, b} : Set (Fin n)) = A
      · rcases hA with ⟨a, b, hab, rfl⟩
        have heq : (fun G : SimpleGraph (Fin n) ↦ ({a, b} : Set (Fin n)) ∈ E(toHyp G)) =
            fun G ↦ G.Adj a b := by
          ext G
          rw [show ({a, b} : Set (Fin n)) = (({a, b} : Finset (Fin n)) : Set (Fin n)) by simp,
            show E(toHyp G) = (@SimpleGraph.toUniformHypergraph (Fin n) _ _ G
              (Classical.decRel G.Adj)).toHypergraph.edgeSet from rfl,
            TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
            @SimpleGraph.insert_mem_toUniformHypergraph_edges (Fin n) _ _ G (Classical.decRel _)]
        rw [heq]
        exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp SimpleGraph.measurable_adj)
      · have heq : (fun G : SimpleGraph (Fin n) ↦ A ∈ E(toHyp G)) = fun _ ↦ False := by
          ext G
          simp only [toHyp, TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
            iff_false, not_exists, not_and]
          rintro f hf rfl
          have hcard : #f = 2 :=
            (@SimpleGraph.mem_toUniformHypergraph_edges (Fin n) _ _ G
              (Classical.decRel _) f |>.mp hf).card_eq
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
          exact hA ⟨a, b, hab, by simp⟩
        rw [heq]
        exact measurable_const
  have hcomp : toHyp ∘ SimpleGraph.fromEdgeSet = K₂.spanningSub ∘ Set.image pairSet := by
    ext S A
    · simp [toHyp, K₂, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
    · simp only [Function.comp_apply, toHyp, K₂, spanningSub_edgeSet, Set.mem_inter_iff,
        Set.mem_image, TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
        TauCeti.UniformHypergraph.mem_edges_complete]
      constructor
      · rintro ⟨f, hf, rfl⟩
        have hnc :=
          (@SimpleGraph.mem_toUniformHypergraph_edges (Fin n) _ _ (SimpleGraph.fromEdgeSet S)
            (Classical.decRel _) f).mp hf
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hnc.card_eq
        have hadj : (SimpleGraph.fromEdgeSet S).Adj a b :=
          (@SimpleGraph.insert_mem_toUniformHypergraph_edges (Fin n) _ _
            (SimpleGraph.fromEdgeSet S) (Classical.decRel _) a b).mp hf
        have hmemS : s(a, b) ∈ S := ((SimpleGraph.fromEdgeSet_adj S).mp hadj).1
        refine ⟨⟨s(a, b), hmemS, ?_⟩, {a, b}, Finset.card_pair hab, rfl⟩
        ext x; simp [pairSet]
      · rintro ⟨⟨e, heS, rfl⟩, ⟨f, hfcard, hfeq⟩⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hfcard
        have he_eq : e = s(a, b) := hpair_inj (by
          ext x
          have hx : x ∈ pairSet e ↔ x ∈ (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
            rw [hfeq]
          simpa [pairSet, Sym2.mem_iff] using hx)
        subst he_eq
        refine ⟨{a, b}, ?_, hfeq⟩
        rw [@SimpleGraph.insert_mem_toUniformHypergraph_edges (Fin n) _ _
          (SimpleGraph.fromEdgeSet S) (Classical.decRel _), SimpleGraph.fromEdgeSet_adj]
        exact ⟨heS, hab⟩
  rw [SimpleGraph.binomialRandom_eq_map, binomialRandomUniform_def,
    Measure.map_map hmeas_toHyp SimpleGraph.measurable_fromEdgeSet,
    ← himg, ← map_image_setBernoulli_of_injective hpair_inj,
    Measure.map_map (measurable_spanningSub K₂) (measurable_image_set_of_injective hpair_inj),
    hcomp]

end BinomialRandomUniform

end Papers.arxiv_2607_06082
