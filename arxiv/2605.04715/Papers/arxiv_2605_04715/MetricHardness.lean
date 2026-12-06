module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2605_04715.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.EncLen

/-!
# General Metric Spaces via `k`-Clique (Section 3)

Formalizes Section 3 of Emmerich, Pereverdieva, and Deutz, *On the Complexity of Minimum Riesz
s-Energy Subset Selection in Euclidean and Ultrametric Spaces* (`arXiv:2605.04715`):

* **Definition 3 (`k`-Clique)** (`Emmerich2026RieszEuclideanAndUltrametric.tex:272-274`):
  recalled via Mathlib's `SimpleGraph.IsNClique` and `CslibFrontier`'s `Cslib.Complexity.Clique`.
* **Lemma 1** (`Emmerich2026RieszEuclideanAndUltrametric.tex:276-286`):
  the `{0, 1, 2}`-valued distance on the vertices of any simple graph `G` defines a genuine
  `MetricSpace`.
* **Theorem 1** (`Emmerich2026RieszEuclideanAndUltrametric.tex:292-294`):
  for every fixed real `s > 0`, `RSSP-Decision` on general finite metric spaces is NP-hard
  (`Cslib.Complexity.NPHard`) via an explicit multi-tape Turing-machine polynomial-time reduction
  from `Cslib.Complexity.Clique`, and for every fixed positive integer `s ≥ 1` with purely
  rational thresholds it is moreover NP-complete (`Cslib.Complexity.NPComplete`).
-/

public section

open PaperLib Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2605_04715

/-! ### Definition 3 and Lemma 1: The `{0, 1, 2}` graph metric -/

/-- **Definition 3 (`k`-Clique)** (`Emmerich2026RieszEuclideanAndUltrametric.tex:272-274`):
a graph `G` on `V` has a `k`-clique if there exists a `k`-element subset `S ⊆ V` whose distinct
vertices are pairwise adjacent in `G`. -/
def HasKClique {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsNClique k S

/-- Carrier wrapper equipping the vertex type `V` of a simple graph `G` with the `{0, 1, 2}`
metric of Lemma 1. -/
@[ext]
structure GraphMetricVertex {V : Type*} (G : SimpleGraph V) where
  /-- Underlying vertex of `G`. -/
  val : V

/-- Equivalence between `V` and `GraphMetricVertex G`. -/
@[expose, simps]
def toGraphMetric {V : Type*} (G : SimpleGraph V) : V ≃ GraphMetricVertex G where
  toFun v := ⟨v⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `{0, 1, 2}`-valued graph distance of **Lemma 1**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:277-284`): `0` if `u = v`, `2` if `u ≠ v` and
`{u, v} ∈ E`, and `1` if `u ≠ v` and `{u, v} ∉ E`. -/
noncomputable def graphMetricDist {V : Type*} (G : SimpleGraph V) (u v : V) : ℝ :=
  have : DecidableEq V := Classical.decEq V
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  if u = v then 0 else if G.Adj u v then 2 else 1

/-- Every value of `graphMetricDist G u v` belongs to `{0, 1, 2}`. -/
theorem graphMetricDist_mem {V : Type*} (G : SimpleGraph V) (u v : V) :
    graphMetricDist G u v ∈ ({0, 1, 2} : Set ℝ) := by
  unfold graphMetricDist
  split_ifs
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 (Set.mem_singleton 2))
  · exact Set.mem_insert_of_mem 0 (Set.mem_insert 1 _)

/-- Exact piecewise evaluation of `graphMetricDist`. -/
theorem graphMetricDist_self {V : Type*} (G : SimpleGraph V) (u : V) :
    graphMetricDist G u u = 0 := by
  simp only [graphMetricDist, ↓reduceIte]

/-- Adjacent vertices lie at distance `2` in `graphMetricDist`. -/
theorem graphMetricDist_of_adj {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    graphMetricDist G u v = 2 := by
  have hne : u ≠ v := G.ne_of_adj h
  simp only [graphMetricDist, hne, ↓reduceIte, h]

/-- Distinct non-adjacent vertices lie at distance `1` in `graphMetricDist`. -/
theorem graphMetricDist_of_not_adj {V : Type*} (G : SimpleGraph V) {u v : V} (hne : u ≠ v)
    (h : ¬G.Adj u v) : graphMetricDist G u v = 1 := by
  simp only [graphMetricDist, hne, ↓reduceIte, h]

private theorem graphMetricDist_one_le_of_ne {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) : 1 ≤ graphMetricDist G u v := by
  by_cases h : G.Adj u v
  · rw [graphMetricDist_of_adj G h]
    norm_num
  · rw [graphMetricDist_of_not_adj G hne h]

private theorem graphMetricDist_le_two {V : Type*} (G : SimpleGraph V) (u v : V) :
    graphMetricDist G u v ≤ 2 := by
  rcases graphMetricDist_mem G u v with h | h | h <;> rw [h] <;> norm_num

/-- **Lemma 1** (`Emmerich2026RieszEuclideanAndUltrametric.tex:276-286`):
`(V, d)` equipped with `graphMetricDist G` is a metric space. -/
@[instance_reducible]
noncomputable def graphMetricSpace {V : Type*} (G : SimpleGraph V) : MetricSpace V where
  dist := graphMetricDist G
  dist_self := graphMetricDist_self G
  dist_comm u v := by
    by_cases huv : u = v
    · rw [huv]
    · by_cases hadj : G.Adj u v
      · rw [graphMetricDist_of_adj G hadj, graphMetricDist_of_adj G hadj.symm]
      · have hnadj : ¬G.Adj v u := fun h ↦ hadj h.symm
        rw [graphMetricDist_of_not_adj G huv hadj,
          graphMetricDist_of_not_adj G (Ne.symm huv) hnadj]
  dist_triangle u w v := by
    by_cases huw : u = w
    · subst huw
      rw [graphMetricDist_self, zero_add]
    · by_cases hwv : w = v
      · subst hwv
        rw [graphMetricDist_self, add_zero]
      · have h1 := graphMetricDist_one_le_of_ne G huw
        have h2 := graphMetricDist_one_le_of_ne G hwv
        have h3 := graphMetricDist_le_two G u v
        linarith
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne
    have := graphMetricDist_one_le_of_ne G hne
    linarith

/-- Canonical `MetricSpace` instance on `GraphMetricVertex G` from **Lemma 1**. -/
noncomputable instance instMetricSpaceGraphMetricVertex {V : Type*} (G : SimpleGraph V) :
    MetricSpace (GraphMetricVertex G) :=
  MetricSpace.induced GraphMetricVertex.val (fun _ _ ↦ GraphMetricVertex.ext) (graphMetricSpace G)

/-- For any `k`-subset `S` of `(V, graphMetricDist G)` and any `s > 0`,
`(k.choose 2) * 2 ^ (-s) ≤ E_s(S) ≤ (k.choose 2)`
(`Emmerich2026RieszEuclideanAndUltrametric.tex:299`). -/
theorem graphMetric_rieszEnergy_bounds {V : Type*} (G : SimpleGraph V) {s : ℝ} (hs : 0 < s)
    {k : ℕ} (S : Finset (GraphMetricVertex G)) (hS : S.card = k) :
    (k.choose 2 : ℝ) * (2 : ℝ) ^ (-s) ≤ rieszEnergy s S ∧
      rieszEnergy s S ≤ (k.choose 2 : ℝ) := by
  subst hS
  constructor
  · exact PaperLib.Metric.choose_mul_rpow_le_rieszEnergy hs fun u _ v _ _ ↦
      graphMetricDist_le_two G u.val v.val
  · simpa only [Real.one_rpow, mul_one] using
      PaperLib.Metric.rieszEnergy_le_choose_mul_rpow hs zero_lt_one fun u _ v _ huv ↦
        graphMetricDist_one_le_of_ne G fun h ↦ huv (GraphMetricVertex.ext h)

/-- Combinatorial core of **Theorem 1**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:297-301`): for every simple graph `G`, integer
`k`, and real exponent `s > 0`, `G` has a `k`-clique if and only if `(V, graphMetricDist G)`
admits a `k`-subset of Riesz `s`-energy at most `(k.choose 2) * 2 ^ (-s)`. -/
theorem hasKClique_iff_rsspDecision {V : Type*} (G : SimpleGraph V) (k : ℕ) {s : ℝ}
    (hs : 0 < s) :
    HasKClique G k ↔
      RSSPDecision (GraphMetricVertex G) k s ((k.choose 2 : ℝ) * (2 : ℝ) ^ (-s)) := by
  constructor
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨S.map (toGraphMetric G).toEmbedding, by rw [Finset.card_map, hcard], ?_⟩
    rw [← hcard, ← Finset.card_map (toGraphMetric G).toEmbedding]
    refine (PaperLib.Metric.rieszEnergy_le_choose_mul_rpow_iff_forall_dist_eq hs
      fun u _ v _ _ ↦ graphMetricDist_le_two G u.val v.val).mpr fun u hu v hv huv ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    have hab : a ≠ b := fun h ↦ huv (by simp only [h])
    exact graphMetricDist_of_adj G (hcl ha hb hab)
  · rintro ⟨S, hcard, hle⟩
    rw [← hcard] at hle
    have hall := (PaperLib.Metric.rieszEnergy_le_choose_mul_rpow_iff_forall_dist_eq hs
      fun u _ v _ _ ↦ graphMetricDist_le_two G u.val v.val).mp hle
    refine ⟨S.map (toGraphMetric G).symm.toEmbedding, ⟨fun a ha b hb hab ↦ ?_,
      by rw [Finset.card_map, hcard]⟩⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    have huv : u ≠ v := fun h ↦ hab (by rw [h])
    have hd : graphMetricDist G u.val v.val = 2 := hall u hu v hv huv
    by_contra hnadj
    have h1 := graphMetricDist_of_not_adj G (fun h ↦ huv (GraphMetricVertex.ext h)) hnadj
    linarith

/-! ### Computational-complexity formalization of Theorem 1 -/

/-- Entry `(i, j)` of a rational distance matrix represented as a list of rows. -/
def matrixEntry (M : List (List ℚ)) (i j : ℕ) : ℚ :=
  (M.getD i []).getD j 0

/-- Predicate asserting that `M` is a valid `n × n` rational metric distance matrix:
vanishing diagonal, strictly positive off-diagonal, symmetry, and triangle inequality. -/
def IsFiniteMetricMatrix (n : ℕ) (M : List (List ℚ)) : Prop :=
  M.length = n ∧
    (∀ i < n, (M.getD i []).length = n) ∧
    (∀ i < n, matrixEntry M i i = 0) ∧
    (∀ i < n, ∀ j < n, i ≠ j → 0 < matrixEntry M i j) ∧
    (∀ i < n, ∀ j < n, matrixEntry M i j = matrixEntry M j i) ∧
    (∀ i < n, ∀ j < n, ∀ l < n,
      matrixEntry M i l ≤ matrixEntry M i j + matrixEntry M j l)

/-- Every valid `n × n` rational metric matrix equips `Fin n` with a canonical `MetricSpace`. -/
@[instance_reducible]
def metricSpaceOfMatrix {n : ℕ} {M : List (List ℚ)} (hM : IsFiniteMetricMatrix n M) :
    MetricSpace (Fin n) where
  dist i j := (matrixEntry M i j : ℝ)
  dist_self i := by exact_mod_cast hM.2.2.1 i i.2
  dist_comm i j := by exact_mod_cast hM.2.2.2.2.1 i i.2 j j.2
  dist_triangle i j l := by exact_mod_cast hM.2.2.2.2.2 i i.2 j j.2 l l.2
  eq_of_dist_eq_zero {i j} h := by
    by_contra hne
    have hpos : (0 : ℝ) < (matrixEntry M i j : ℝ) :=
      by exact_mod_cast hM.2.2.2.1 i i.2 j j.2 (Fin.val_ne_of_ne hne)
    linarith

/-- Discrete Riesz `s`-energy of a subset `S ⊆ Fin n` in the metric space defined by `M`,
agreeing definitionally with `rieszEnergy s S` under `metricSpaceOfMatrix hM`. -/
noncomputable def matrixRieszEnergy {n : ℕ} (M : List (List ℚ)) (s : ℝ) (S : Finset (Fin n)) :
    ℝ :=
  (∑ p ∈ S.offDiag, (matrixEntry M p.1 p.2 : ℝ) ^ (-s)) / 2

/-- `matrixRieszEnergy` coincides with canonical `rieszEnergy` on `metricSpaceOfMatrix hM`. -/
theorem matrixRieszEnergy_eq_rieszEnergy {n : ℕ} {M : List (List ℚ)}
    (hM : IsFiniteMetricMatrix n M) (s : ℝ) (S : Finset (Fin n)) :
    matrixRieszEnergy M s S =
      @rieszEnergy (Fin n) (metricSpaceOfMatrix hM).toDist s S := by
  let ms := metricSpaceOfMatrix hM
  change matrixRieszEnergy M s S =
    @PaperLib.Metric.rieszEnergy (Fin n) ms.toDist s S
  rw [@PaperLib.Metric.rieszEnergy_eq_sum_offDiag_div_two (Fin n) ms.toDist]
  congr 1

/-- Binary encoding of rational distance matrices `List (List ℚ)`. -/
public abbrev encRatMatrix : List (List ℚ) ↪ List Bool :=
  encList (encList encRat)

/-- Encoded instance of general-metric `RSSP-Decision` at a fixed real exponent `s > 0`, with
an `n × n` rational metric matrix, target size `k`, and exact real threshold
`threshCoeff * threshBase ^ (-s)` (`Emmerich2026RieszEuclideanAndUltrametric.tex:248, 301`;
setting `threshBase = 1` recovers any rational threshold `threshCoeff`). -/
@[ext]
structure FiniteMetricRSSPInstance where
  /-- Number of points in the finite metric space. -/
  n : ℕ
  /-- Rational `n × n` distance matrix. -/
  distMatrix : List (List ℚ)
  /-- Target subset cardinality `k`. -/
  k : ℕ
  /-- Rational coefficient `c` of the threshold `T = c * b ^ (-s)`. -/
  threshCoeff : ℚ
  /-- Positive rational base distance `b` of the threshold `T = c * b ^ (-s)`. -/
  threshBase : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `FiniteMetricRSSPInstance`. -/
enc_structure encFiniteMetricRSSPInstance : FiniteMetricRSSPInstance where
  n : encNat,
  distMatrix : encRatMatrix,
  k : encNat,
  threshCoeff : encRat,
  threshBase : encRat

attribute [local fun_prop] encFiniteMetricRSSPInstance_n_polyTime
  encFiniteMetricRSSPInstance_distMatrix_polyTime
  encFiniteMetricRSSPInstance_k_polyTime
  encFiniteMetricRSSPInstance_threshCoeff_polyTime
  encFiniteMetricRSSPInstance_threshBase_polyTime
  encFiniteMetricRSSPInstance_mk_polyTime

/-- The decision language **RSSP-Decision** for general finite metric spaces at fixed exponent
`s : ℝ` (`Emmerich2026RieszEuclideanAndUltrametric.tex:248, 293`). -/
def FiniteMetricRSSPDecision (s : ℝ) : Set FiniteMetricRSSPInstance :=
  {x | ∃ hM : IsFiniteMetricMatrix x.n x.distMatrix,
    0 < x.threshBase ∧
      @RSSPDecision (Fin x.n) (metricSpaceOfMatrix hM).toDist x.k s
        ((x.threshCoeff : ℝ) * (x.threshBase : ℝ) ^ (-s))}

/-- Distance matrix produced from an encoded graph `G` using Lemma 1's `{0, 1, 2}` metric on its
deduplicated declared vertices `G.distinctVertices`. -/
def graphMetricMatrix (G : Graph) : List (List ℚ) :=
  let vs := G.distinctVertices
  vs.map fun u ↦ vs.map fun v ↦ if u = v then 0 else if G.adjBool u v then 2 else 1

private theorem matrixEntry_graphMetricMatrix (G : Graph) {i j : ℕ}
    (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length) :
    matrixEntry (graphMetricMatrix G) i j =
      if i = j then 0
      else if G.adjBool G.distinctVertices[i] G.distinctVertices[j] then 2 else 1 := by
  have heq_iff : (G.distinctVertices[i] = G.distinctVertices[j]) ↔ i = j :=
    G.nodup_distinctVertices.getElem_inj_iff
  simp only [matrixEntry, graphMetricMatrix, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    heq_iff]

/-- `graphMetricMatrix G` is a valid rational finite metric matrix (**Lemma 1** on encoded
graphs). -/
theorem isFiniteMetricMatrix_graphMetricMatrix (G : Graph) :
    IsFiniteMetricMatrix G.distinctVertices.length (graphMetricMatrix G) := by
  set n := G.distinctVertices.length
  refine ⟨by simp only [graphMetricMatrix, List.length_map, n], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [graphMetricMatrix, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.length_map, n]
  · intro i hi
    rw [matrixEntry_graphMetricMatrix G hi hi]
    simp only [↓reduceIte]
  · intro i hi j hj hij
    rw [matrixEntry_graphMetricMatrix G hi hj]
    simp only [hij, ↓reduceIte]
    split_ifs <;> norm_num
  · intro i hi j hj
    rw [matrixEntry_graphMetricMatrix G hi hj, matrixEntry_graphMetricMatrix G hj hi]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
    · have hji : j ≠ i := Ne.symm hij
      have hsymm : G.adjBool G.distinctVertices[i] G.distinctVertices[j] =
          G.adjBool G.distinctVertices[j] G.distinctVertices[i] := by
        apply Bool.eq_iff_iff.mpr
        rw [Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff, SimpleGraph.adj_comm]
      simp only [hij, hji, hsymm, ↓reduceIte]
  · intro i hi j hj l hl
    rw [matrixEntry_graphMetricMatrix G hi hl, matrixEntry_graphMetricMatrix G hi hj,
      matrixEntry_graphMetricMatrix G hj hl]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, zero_add, le_refl]
    · by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte, add_zero, le_refl]
      · simp only [hij, hjl, ↓reduceIte]
        split_ifs <;> norm_num

/-- Polynomial-time reduction from `k`-Clique to general-metric `RSSP-Decision`
(`Emmerich2026RieszEuclideanAndUltrametric.tex:297-302`). -/
def cliqueToMetricRSSP (x : CliqueInstance) : FiniteMetricRSSPInstance where
  n := x.graph.distinctVertices.length
  distMatrix := graphMetricMatrix x.graph
  k := x.m
  threshCoeff := ((x.m * (x.m - 1) / 2 : ℕ) : ℚ)
  threshBase := 2

/-- `cliqueToMetricRSSP` is computable in polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_cliqueToMetricRSSP :
    ComputableInPolyTime cliqueToMetricRSSP encCliqueInstance encFiniteMetricRSSPInstance := by
  have hmat : ComputableInPolyTime (fun x : CliqueInstance ↦ graphMetricMatrix x.graph)
      encCliqueInstance encRatMatrix := by
    have hrow : ComputableInPolyTime
        (fun p : (CliqueInstance × ℕ) × ℕ ↦
          if p.1.2 = p.2 then (0 : ℚ) else if p.1.1.graph.adjBool p.1.2 p.2 then 2 else 1)
        (encPair (encPair encCliqueInstance encNat) encNat) encRat := by
      fun_prop
    unfold graphMetricMatrix
    fun_prop
  have hchoose : ComputableInPolyTime
      (fun x : CliqueInstance ↦ ((x.m * (x.m - 1) / 2 : ℕ) : ℚ))
      encCliqueInstance encRat := by
    fun_prop
  have hn : ComputableInPolyTime
      (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  unfold cliqueToMetricRSSP
  fun_prop

/-- Exact correctness of the `k`-Clique to `RSSP-Decision` reduction for every `s > 0`. -/
theorem cliqueToMetricRSSP_mem_iff {s : ℝ} (hs : 0 < s) (x : CliqueInstance) :
    cliqueToMetricRSSP x ∈ FiniteMetricRSSPDecision s ↔ x ∈ Clique := by
  set G := x.graph
  set n := G.distinctVertices.length
  have hM := isFiniteMetricMatrix_graphMetricMatrix G
  have hcoeff : (((x.m * (x.m - 1) / 2 : ℕ) : ℚ) : ℝ) = (x.m.choose 2 : ℝ) := by
    rw [Nat.choose_two_right]
    norm_cast
  -- Isometric equivalence between `(Fin n, metricSpaceOfMatrix hM)` and
  -- `GraphMetricVertex G.induced`.
  let e : Fin n ≃ GraphMetricVertex G.induced := G.vertexEquiv.trans (toGraphMetric G.induced)
  have hdist : ∀ i j : Fin n,
      (matrixEntry (graphMetricMatrix G) i j : ℝ) =
        @dist (GraphMetricVertex G.induced) _ (e i) (e j) := by
    intro i j
    rw [matrixEntry_graphMetricMatrix G i.2 j.2]
    have hvi : (G.vertexEquiv i : ℕ) = G.distinctVertices[i.1] := by
      simp only [G.vertexEquiv_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
        Option.getD_some]
    have hvj : (G.vertexEquiv j : ℕ) = G.distinctVertices[j.1] := by
      simp only [G.vertexEquiv_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2,
        Option.getD_some]
    change (((if (i : ℕ) = (j : ℕ) then (0 : ℚ)
      else if G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] then 2 else 1) : ℚ) : ℝ) =
      graphMetricDist G.induced (G.vertexEquiv i) (G.vertexEquiv j)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Rat.cast_zero]
      exact (graphMetricDist_self G.induced _).symm
    · have hij_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      have hne_v : G.vertexEquiv i ≠ G.vertexEquiv j := G.vertexEquiv.injective.ne hij
      simp only [hij_val, ↓reduceIte]
      by_cases hadj : G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j)
      · have hadj' : G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] = true := by
          rw [Graph.adjBool_eq_true_iff, ← hvi, ← hvj]
          exact hadj
        simp only [hadj', ↓reduceIte, Rat.cast_ofNat]
        exact (graphMetricDist_of_adj G.induced hadj).symm
      · have hnadj' : G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] = false := by
          rw [Bool.eq_false_iff, ne_eq, Graph.adjBool_eq_true_iff, ← hvi, ← hvj]
          exact hadj
        simp only [hnadj', Bool.false_eq_true, ↓reduceIte, Rat.cast_one]
        exact (graphMetricDist_of_not_adj G.induced hne_v hadj).symm
  have hiso : @Isometry (Fin n) (GraphMetricVertex G.induced)
      (metricSpaceOfMatrix hM).toPseudoMetricSpace.toPseudoEMetricSpace
      inferInstance e := by
    let ms := metricSpaceOfMatrix hM
    exact (@Isometry.of_dist_eq (Fin n) (GraphMetricVertex G.induced)
      ms.toPseudoMetricSpace inferInstance e fun i j ↦ (hdist i j).symm)
  have hcl_iff : x ∈ Clique ↔ HasKClique G.induced x.m := Iff.rfl
  rw [hcl_iff, hasKClique_iff_rsspDecision G.induced x.m hs]
  simp only [FiniteMetricRSSPDecision, cliqueToMetricRSSP, Set.mem_ofPred, hcoeff]
  have h2cast : ((2 : ℚ) : ℝ) = 2 := by norm_num
  have h2pos : (0 : ℚ) < 2 := by norm_num
  constructor
  · rintro ⟨hM', _, S, hSc, hSle⟩
    refine ⟨S.map e.toEmbedding, by rw [Finset.card_map, hSc], ?_⟩
    have heq : rieszEnergy s (S.map e.toEmbedding) =
        @rieszEnergy (Fin n) (metricSpaceOfMatrix hM').toDist s S :=
      @PaperLib.Metric.rieszEnergy_map_isometry (Fin n)
        (metricSpaceOfMatrix hM).toPseudoMetricSpace (GraphMetricVertex G.induced)
        inferInstance s e.toEmbedding hiso S
    rw [heq, ← h2cast]
    exact hSle
  · rintro ⟨T, hTc, hTle⟩
    set S : Finset (Fin n) := T.map e.symm.toEmbedding
    refine ⟨hM, h2pos, S, by rw [Finset.card_map, hTc], ?_⟩
    have hmap : S.map e.toEmbedding = T := by
      ext z
      simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    have heq : rieszEnergy s (S.map e.toEmbedding) =
        @rieszEnergy (Fin n) (metricSpaceOfMatrix hM).toDist s S :=
      @PaperLib.Metric.rieszEnergy_map_isometry (Fin n)
        (metricSpaceOfMatrix hM).toPseudoMetricSpace (GraphMetricVertex G.induced)
        inferInstance s e.toEmbedding hiso S
    rw [hmap] at heq
    rw [← heq, h2cast]
    exact hTle

/-- Polynomial-time many-one reduction from `Clique` to `FiniteMetricRSSPDecision s` for every
fixed real exponent `s > 0`. -/
theorem polyTimeReducible_Clique_FiniteMetricRSSPDecision {s : ℝ} (hs : 0 < s) :
    PolyTimeReducible encCliqueInstance encFiniteMetricRSSPInstance
      Clique (FiniteMetricRSSPDecision s) :=
  ⟨cliqueToMetricRSSP, computableInPolyTime_cliqueToMetricRSSP,
    fun x ↦ (cliqueToMetricRSSP_mem_iff hs x).symm⟩

/-- **Theorem 1** (`Emmerich2026RieszEuclideanAndUltrametric.tex:292-294`):
for every fixed real exponent `s > 0`, `RSSP-Decision` is NP-hard for general finite metric
spaces. -/
theorem finiteMetricRSSPDecision_npHard {s : ℝ} (hs : 0 < s) :
    NPHard encFiniteMetricRSSPInstance (FiniteMetricRSSPDecision s) :=
  Clique_npHard.trans (polyTimeReducible_Clique_FiniteMetricRSSPDecision hs)

/-! ### Pure-rational specialization for fixed positive integer `s` (Theorem 1 proof remark) -/

/-- Purely rational instance of general-metric `RSSP-Decision` for a fixed positive integer
exponent `s ≥ 1` (`Emmerich2026RieszEuclideanAndUltrametric.tex:301`): `n × n` rational distance
matrix, target cardinality `k`, and rational threshold `threshold : ℚ`. -/
@[ext]
structure FiniteMetricRSSPRatInstance where
  /-- Number of points in the finite metric space. -/
  n : ℕ
  /-- Rational `n × n` distance matrix. -/
  distMatrix : List (List ℚ)
  /-- Target subset cardinality `k`. -/
  k : ℕ
  /-- Rational energy threshold `T`. -/
  threshold : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `FiniteMetricRSSPRatInstance`. -/
enc_structure encFiniteMetricRSSPRatInstance : FiniteMetricRSSPRatInstance where
  n : encNat,
  distMatrix : encRatMatrix,
  k : encNat,
  threshold : encRat

attribute [local fun_prop] encFiniteMetricRSSPRatInstance_n_polyTime
  encFiniteMetricRSSPRatInstance_distMatrix_polyTime
  encFiniteMetricRSSPRatInstance_k_polyTime
  encFiniteMetricRSSPRatInstance_threshold_polyTime
  encFiniteMetricRSSPRatInstance_mk_polyTime

/-- Purely rational general-metric `RSSP-Decision` language for fixed integer exponent `s : ℕ`. -/
def FiniteMetricRSSPRatDecision (s : ℕ) : Set FiniteMetricRSSPRatInstance :=
  {x | ∃ hM : IsFiniteMetricMatrix x.n x.distMatrix,
    @RSSPDecision (Fin x.n) (metricSpaceOfMatrix hM).toDist x.k (s : ℝ) (x.threshold : ℝ)}

/-- Purely rational polynomial-time reduction from `Clique` to `FiniteMetricRSSPRatDecision s`
for any fixed positive integer `s ≥ 1`. -/
def cliqueToMetricRSSPRat (s : ℕ) (x : CliqueInstance) : FiniteMetricRSSPRatInstance where
  n := x.graph.distinctVertices.length
  distMatrix := graphMetricMatrix x.graph
  k := x.m
  threshold := ((x.m * (x.m - 1) / 2 : ℕ) : ℚ) * ((2 : ℚ) ^ s)⁻¹

/-- For every fixed positive integer `s ≥ 1`, purely rational general-metric `RSSP-Decision` is
NP-hard (`Emmerich2026RieszEuclideanAndUltrametric.tex:293, 301`). -/
theorem finiteMetricRSSPRatDecision_npHard {s : ℕ} (hs : 0 < s) :
    NPHard encFiniteMetricRSSPRatInstance (FiniteMetricRSSPRatDecision s) := by
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  refine Clique_npHard.trans ⟨cliqueToMetricRSSPRat s, ?_, fun x ↦ ?_⟩
  · have hmat : ComputableInPolyTime (fun x : CliqueInstance ↦ graphMetricMatrix x.graph)
        encCliqueInstance encRatMatrix :=
      encFiniteMetricRSSPInstance_distMatrix_polyTime computableInPolyTime_cliqueToMetricRSSP
    have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
        encCliqueInstance encNat :=
      encFiniteMetricRSSPInstance_n_polyTime computableInPolyTime_cliqueToMetricRSSP
    have hc : ComputableInPolyTime
        (fun x : CliqueInstance ↦ ((x.m * (x.m - 1) / 2 : ℕ) : ℚ))
        encCliqueInstance encRat :=
      encFiniteMetricRSSPInstance_threshCoeff_polyTime computableInPolyTime_cliqueToMetricRSSP
    have hconst : ComputableInPolyTime (fun _ : CliqueInstance ↦ ((2 : ℚ) ^ s)⁻¹)
        encCliqueInstance encRat := ComputableInPolyTime.const _
    unfold cliqueToMetricRSSPRat
    fun_prop
  · rw [← cliqueToMetricRSSP_mem_iff hs_real x]
    simp only [FiniteMetricRSSPDecision, FiniteMetricRSSPRatDecision, cliqueToMetricRSSP,
      cliqueToMetricRSSPRat, Set.mem_ofPred]
    have hthresh : ((((x.m * (x.m - 1) / 2 : ℕ) : ℚ) * ((2 : ℚ) ^ s)⁻¹ : ℚ) : ℝ) =
        (((x.m * (x.m - 1) / 2 : ℕ) : ℚ) : ℝ) * ((2 : ℚ) : ℝ) ^ (-(s : ℝ)) := by
      push_cast
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    rw [hthresh]
    exact ⟨fun ⟨hM, _, hR⟩ ↦ ⟨hM, hR⟩, fun ⟨hM, hR⟩ ↦ ⟨hM, by norm_num, hR⟩⟩

/-- Non-vacuity witness for Section 3 (`FiniteMetricRSSPDecision`): on a 4-vertex graph containing
a triangle `{0, 1, 2}` and an isolated vertex `3`, the reduced metric instance with `k = 3` is a
YES-instance of `FiniteMetricRSSPDecision s` for every `s > 0`, whereas with `k = 4` it is a
NO-instance. -/
theorem finiteMetricRSSPDecision_nonvacuity {s : ℝ} (hs : 0 < s) :
    let G : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (0, 2)]⟩
    cliqueToMetricRSSP ⟨G, 3⟩ ∈ FiniteMetricRSSPDecision s ∧
      cliqueToMetricRSSP ⟨G, 4⟩ ∉ FiniteMetricRSSPDecision s := by
  intro G
  rw [cliqueToMetricRSSP_mem_iff hs, cliqueToMetricRSSP_mem_iff hs,
    mem_Clique_iff, mem_Clique_iff]
  constructor
  · refine ⟨{0, 1, 2}, by decide, ⟨fun u hu v hv huv ↦ ?_, by decide⟩⟩
    rw [Graph.toSimpleGraph_adj]
    refine ⟨huv, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | decide
  · rintro ⟨S, hSV, hcl, hcard⟩
    have hsub : S ⊆ ({0, 1, 2, 3} : Finset ℕ) := fun v hv ↦ by
      simpa only [G, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false] using hSV v hv
    have heq : S = {0, 1, 2, 3} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    subst heq
    have hadj : G.toSimpleGraph.Adj 0 3 := hcl (by decide) (by decide) (by decide)
    rw [Graph.toSimpleGraph_adj] at hadj
    exact (by decide : ¬((0, 3) ∈ G.edges ∨ (3, 0) ∈ G.edges)) hadj.2

end Papers.arxiv_2605_04715
