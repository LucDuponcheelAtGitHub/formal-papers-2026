module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Kamil Pustelnik, Jacek
   Szybowski, "Geometric mean-based pairwise comparison method with the reference values --
   statistical approach", arXiv:2607.10038 (v3), https://arxiv.org/abs/2607.10038v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10038.StatisticalInference
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Sort
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Quality Indicators and Tie Clustering for Geometric HRE

Formalizes Section 5 (`sec:Quality-of-the`) of Kułakowski, Pustelnik, and Szybowski
(`arXiv:2607.10038v3`): the pairwise order probability matrix $\mathcal{P}$, ordered
pair-selection sets $\mathrm{PSP}_G(C)$, the quality indicators $\mathrm{lcPOI}$ (least certain
pairwise order index) and $\mathrm{alPOI}$ (average likelihood pairwise order index) across
non-reference ($I_U \times I_U$), mixed ($I_U \times I_K \cup I_K \times I_U$), and active
($I_U \times I_K \cup I_K \times I_U \cup I_U \times I_U$) index regimes, together with tied
pairs, tie partitions, the greedy tie-clustering algorithm, and cluster-averaged priority
weights.

## Main declarations

- `Papers.arxiv_2607_10038.HREInstance.orderProbMatrix`, `pspPairs`, `pspValues`, `lcPOI`,
  `lcPOIDefault`, `alPOI`: order probability matrix $\mathcal{P}$ and quality indicators.
- `Papers.arxiv_2607_10038.HREInstance.nonRefPairSet`, `mixedPairSet`, `allActivePairSet`,
  `lcPOI_U`, `alPOI_U`, `lcPOI_K`, `alPOI_K`, `lcPOI_UK`, `alPOI_UK`: restricted pair sets and
  specialized indices, with monotonicity, bounds, and the $1/2$ lower bound.
- `Papers.arxiv_2607_10038.IsSortedRanking`, `IsTiedPair`, `IsFinsetPartition`,
  `IsTiePartition`: weight rankings, tied pairs, finite partitions, and tie partitions.
- `Papers.arxiv_2607_10038.tieCluster`, `tieClusterWeights`: greedy tie-clustering algorithm
  (Algorithm 1) and cluster-averaged weight vector, with correctness, sum preservation,
  positivity, and inter-cluster monotonicity under standard Lean axioms.

## Source correspondence

- Section 5.1 (Definitions 5–6, lines 1187–1248).
- Section 5.2 (Definitions 7–8, Algorithm 1, eq. (23), lines 1249–1331).
-/

@[expose] public section

namespace Papers.arxiv_2607_10038

open Finset BigOperators Matrix

/-! ### Section 5.1: Quality Indicators (`PSP_G`, `lcPOI`, `alPOI`) -/

namespace HREInstance

variable {n : ℕ} (H : HREInstance n)

/-- Matrix $\mathcal{P} = [P(a_i \prec a_j \mid \text{data})]$ of pairwise order
probabilities (Section 5.2, line 1337). -/
noncomputable def orderProbMatrix : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ H.pairOrderProb i j

@[simp]
theorem orderProbMatrix_apply (i j : Fin n) :
    H.orderProbMatrix i j = H.pairOrderProb i j := rfl

theorem orderProbMatrix_nonneg (i j : Fin n) : 0 ≤ H.orderProbMatrix i j :=
  H.pairOrderProb_nonneg i j

theorem orderProbMatrix_le_one (i j : Fin n) : H.orderProbMatrix i j ≤ 1 :=
  H.pairOrderProb_le_one i j

/-- Set of weight-consistent distinct ordered pairs $(i, j) \in G$ with $i \neq j$ and
$w_i \le w_j$ indexing $\mathrm{PSP}_G(C)$ (lines 1195–1200). -/
noncomputable def pspPairs (G : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n)
    (fun p ↦ p.1 ≠ p.2 ∧
      H.fullNormWeights H.ghreEstimator p.1 ≤ H.fullNormWeights H.ghreEstimator p.2)
    (Classical.decPred _) G

@[simp]
theorem mem_pspPairs_iff (G : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    p ∈ H.pspPairs G ↔
      p ∈ G ∧ p.1 ≠ p.2 ∧
        H.fullNormWeights H.ghreEstimator p.1 ≤ H.fullNormWeights H.ghreEstimator p.2 :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

theorem pspPairs_mono {G₁ G₂ : Finset (Fin n × Fin n)} (hsub : G₁ ⊆ G₂) :
    H.pspPairs G₁ ⊆ H.pspPairs G₂ :=
  fun _ hp ↦ (H.mem_pspPairs_iff _ _).mpr
    ⟨hsub ((H.mem_pspPairs_iff _ _).mp hp).1, ((H.mem_pspPairs_iff _ _).mp hp).2⟩

/-- Multiset $\mathrm{PSP}_G(C)$ of pairwise order probabilities indexed by `pspPairs G`
(lines 1195–1200). -/
noncomputable def pspValues (G : Finset (Fin n × Fin n)) : Multiset ℝ :=
  (H.pspPairs G).val.map fun p ↦ H.pairOrderProb p.1 p.2

theorem pspValues_card_eq (G : Finset (Fin n × Fin n)) :
    (H.pspValues G).card = (H.pspPairs G).card := by
  simp [pspValues]

theorem pspValues_sum_eq (G : Finset (Fin n × Fin n)) :
    (H.pspValues G).sum = ∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2 :=
  rfl

/-- Definition 5 (line 1204): least certain pairwise order index
$\mathrm{lcPOI}(C, G) = \min \mathrm{PSP}_G(C)$. -/
noncomputable def lcPOI (G : Finset (Fin n × Fin n)) (hne : (H.pspPairs G).Nonempty) : ℝ :=
  (H.pspPairs G).inf' hne fun p ↦ H.pairOrderProb p.1 p.2

theorem lcPOI_def (G : Finset (Fin n × Fin n)) (hne : (H.pspPairs G).Nonempty) :
    H.lcPOI G hne = (H.pspPairs G).inf' hne fun p ↦ H.pairOrderProb p.1 p.2 := rfl

/-- Totalized version of `lcPOI` defaulting to `1` when `pspPairs G` is empty. -/
noncomputable def lcPOIDefault (G : Finset (Fin n × Fin n)) : ℝ :=
  if hne : (H.pspPairs G).Nonempty then H.lcPOI G hne else 1

@[simp]
theorem lcPOIDefault_of_nonempty {G : Finset (Fin n × Fin n)}
    (hne : (H.pspPairs G).Nonempty) :
    H.lcPOIDefault G = H.lcPOI G hne := by
  simp [lcPOIDefault, hne]

@[simp]
theorem lcPOIDefault_of_empty {G : Finset (Fin n × Fin n)}
    (hempty : ¬ (H.pspPairs G).Nonempty) :
    H.lcPOIDefault G = 1 := by
  simp [lcPOIDefault, hempty]

/-- Definition 6 (line 1220): average likelihood pairwise order index
$\mathrm{alPOI}(C, G) = \mathrm{mean}\,\mathrm{PSP}_G(C)$. -/
noncomputable def alPOI (G : Finset (Fin n × Fin n)) : ℝ :=
  (∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2) / ((H.pspPairs G).card : ℝ)

theorem alPOI_def (G : Finset (Fin n × Fin n)) :
    H.alPOI G = (∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2) / ((H.pspPairs G).card : ℝ) :=
  rfl

/-- Non-reference index pair set $I_U \times I_U$ (line 1202). -/
def nonRefPairSet : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ∉ H.isRef ∧ p.2 ∉ H.isRef

@[simp]
theorem mem_nonRefPairSet_iff (p : Fin n × Fin n) :
    p ∈ H.nonRefPairSet ↔ p.1 ∉ H.isRef ∧ p.2 ∉ H.isRef := by
  simp [nonRefPairSet]

/-- Mixed index pair set $(I_U \times I_K) \cup (I_K \times I_U)$ (lines 1231–1235). -/
def mixedPairSet : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    (p.1 ∉ H.isRef ∧ p.2 ∈ H.isRef) ∨ (p.1 ∈ H.isRef ∧ p.2 ∉ H.isRef)

@[simp]
theorem mem_mixedPairSet_iff (p : Fin n × Fin n) :
    p ∈ H.mixedPairSet ↔
      (p.1 ∉ H.isRef ∧ p.2 ∈ H.isRef) ∨ (p.1 ∈ H.isRef ∧ p.2 ∉ H.isRef) := by
  simp [mixedPairSet]

/-- All active index pairs $(I_U \times I_K) \cup (I_K \times I_U) \cup (I_U \times I_U)$
containing at least one non-reference alternative (lines 1243–1246). -/
def allActivePairSet : Finset (Fin n × Fin n) :=
  H.nonRefPairSet ∪ H.mixedPairSet

@[simp]
theorem mem_allActivePairSet_iff (p : Fin n × Fin n) :
    p ∈ H.allActivePairSet ↔ p.1 ∉ H.isRef ∨ p.2 ∉ H.isRef := by
  simp only [allActivePairSet, Finset.mem_union, mem_nonRefPairSet_iff, mem_mixedPairSet_iff]
  tauto

/-- Non-reference least certain pairwise order index $\mathrm{lcPOI}_U(C)$ (line 1208). -/
noncomputable def lcPOI_U (hne : (H.pspPairs H.nonRefPairSet).Nonempty) : ℝ :=
  H.lcPOI H.nonRefPairSet hne

/-- Non-reference average likelihood pairwise order index $\mathrm{alPOI}_U(C)$ (line 1224). -/
noncomputable def alPOI_U : ℝ :=
  H.alPOI H.nonRefPairSet

/-- Mixed least certain pairwise order index $\mathrm{lcPOI}_K(C)$ (line 1231). -/
noncomputable def lcPOI_K (hne : (H.pspPairs H.mixedPairSet).Nonempty) : ℝ :=
  H.lcPOI H.mixedPairSet hne

/-- Mixed average likelihood pairwise order index $\mathrm{alPOI}_K(C)$ (line 1232). -/
noncomputable def alPOI_K : ℝ :=
  H.alPOI H.mixedPairSet

/-- Active least certain pairwise order index $\mathrm{lcPOI}_{UK}(C)$ (line 1243). -/
noncomputable def lcPOI_UK (hne : (H.pspPairs H.allActivePairSet).Nonempty) : ℝ :=
  H.lcPOI H.allActivePairSet hne

/-- Active average likelihood pairwise order index $\mathrm{alPOI}_{UK}(C)$ (line 1244). -/
noncomputable def alPOI_UK : ℝ :=
  H.alPOI H.allActivePairSet

@[simp]
theorem lcPOI_U_eq (hne : (H.pspPairs H.nonRefPairSet).Nonempty) :
    H.lcPOI_U hne = H.lcPOI H.nonRefPairSet hne := rfl

@[simp]
theorem alPOI_U_eq : H.alPOI_U = H.alPOI H.nonRefPairSet := rfl

@[simp]
theorem lcPOI_K_eq (hne : (H.pspPairs H.mixedPairSet).Nonempty) :
    H.lcPOI_K hne = H.lcPOI H.mixedPairSet hne := rfl

@[simp]
theorem alPOI_K_eq : H.alPOI_K = H.alPOI H.mixedPairSet := rfl

@[simp]
theorem lcPOI_UK_eq (hne : (H.pspPairs H.allActivePairSet).Nonempty) :
    H.lcPOI_UK hne = H.lcPOI H.allActivePairSet hne := rfl

@[simp]
theorem alPOI_UK_eq : H.alPOI_UK = H.alPOI H.allActivePairSet := rfl

theorem lcPOI_nonneg (G : Finset (Fin n × Fin n)) (hne : (H.pspPairs G).Nonempty) :
    0 ≤ H.lcPOI G hne :=
  Finset.le_inf' hne _ fun p _ ↦ H.pairOrderProb_nonneg p.1 p.2

theorem lcPOI_le_one (G : Finset (Fin n × Fin n)) (hne : (H.pspPairs G).Nonempty) :
    H.lcPOI G hne ≤ 1 := by
  obtain ⟨p, hp⟩ := hne
  exact (Finset.inf'_le _ hp).trans (H.pairOrderProb_le_one p.1 p.2)

theorem lcPOIDefault_nonneg (G : Finset (Fin n × Fin n)) : 0 ≤ H.lcPOIDefault G := by
  by_cases hne : (H.pspPairs G).Nonempty
  · rw [H.lcPOIDefault_of_nonempty hne]; exact H.lcPOI_nonneg G hne
  · rw [H.lcPOIDefault_of_empty hne]; exact zero_le_one

theorem lcPOIDefault_le_one (G : Finset (Fin n × Fin n)) : H.lcPOIDefault G ≤ 1 := by
  by_cases hne : (H.pspPairs G).Nonempty
  · rw [H.lcPOIDefault_of_nonempty hne]; exact H.lcPOI_le_one G hne
  · rw [H.lcPOIDefault_of_empty hne]

theorem alPOI_nonneg (G : Finset (Fin n × Fin n)) : 0 ≤ H.alPOI G :=
  div_nonneg (Finset.sum_nonneg fun p _ ↦ H.pairOrderProb_nonneg p.1 p.2)
    (Nat.cast_nonneg _)

theorem lcPOI_le_alPOI (G : Finset (Fin n × Fin n)) (hne : (H.pspPairs G).Nonempty) :
    H.lcPOI G hne ≤ H.alPOI G := by
  have hcard : (0 : ℝ) < ((H.pspPairs G).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hsum : ((H.pspPairs G).card : ℝ) * H.lcPOI G hne ≤
      ∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2 := by
    calc
      ((H.pspPairs G).card : ℝ) * H.lcPOI G hne
        = ∑ _p ∈ H.pspPairs G, H.lcPOI G hne := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2 :=
          Finset.sum_le_sum fun p hp ↦ Finset.inf'_le _ hp
  rw [alPOI, le_div_iff₀ hcard]
  linarith

theorem alPOI_le_one (G : Finset (Fin n × Fin n)) : H.alPOI G ≤ 1 := by
  by_cases hne : (H.pspPairs G).Nonempty
  · have hcard : (0 : ℝ) < ((H.pspPairs G).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hsum : ∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2 ≤
        ((H.pspPairs G).card : ℝ) := by
      calc
        ∑ p ∈ H.pspPairs G, H.pairOrderProb p.1 p.2
          ≤ ∑ _p ∈ H.pspPairs G, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ H.pairOrderProb_le_one p.1 p.2
        _ = ((H.pspPairs G).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [alPOI, div_le_one hcard]
    exact hsum
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [alPOI, hne]

theorem lcPOI_anti {G₁ G₂ : Finset (Fin n × Fin n)} (hsub : G₁ ⊆ G₂)
    (hne₁ : (H.pspPairs G₁).Nonempty)
    (hne₂ : (H.pspPairs G₂).Nonempty := hne₁.mono (H.pspPairs_mono hsub)) :
    H.lcPOI G₂ hne₂ ≤ H.lcPOI G₁ hne₁ :=
  Finset.le_inf' hne₁ _ fun _ hp ↦ Finset.inf'_le _ (H.pspPairs_mono hsub hp)

theorem lcPOI_UK_le_lcPOI_U (hneU : (H.pspPairs H.nonRefPairSet).Nonempty)
    (hneUK : (H.pspPairs H.allActivePairSet).Nonempty :=
      hneU.mono (H.pspPairs_mono Finset.subset_union_left)) :
    H.lcPOI_UK hneUK ≤ H.lcPOI_U hneU :=
  H.lcPOI_anti Finset.subset_union_left hneU hneUK

theorem lcPOI_UK_le_lcPOI_K (hneK : (H.pspPairs H.mixedPairSet).Nonempty)
    (hneUK : (H.pspPairs H.allActivePairSet).Nonempty :=
      hneK.mono (H.pspPairs_mono Finset.subset_union_right)) :
    H.lcPOI_UK hneUK ≤ H.lcPOI_K hneK :=
  H.lcPOI_anti Finset.subset_union_right hneK hneUK

private lemma half_le_lcPOI_of_subset_allActive (hdof : 0 < H.degreesOfFreedom)
    {G : Finset (Fin n × Fin n)} (hsub : G ⊆ H.allActivePairSet)
    (hne : (H.pspPairs G).Nonempty) :
    1 / 2 ≤ H.lcPOI G hne := by
  refine Finset.le_inf' hne _ fun p hp ↦ ?_
  have hmem := (H.mem_pspPairs_iff G p).mp hp
  have hact := (H.mem_allActivePairSet_iff p).mp (hsub hmem.1)
  have : NeZero n := ⟨(Fin.pos p.1).ne'⟩
  have hle_unnorm : H.fullUnnormWeights H.ghreEstimator p.1 ≤
      H.fullUnnormWeights H.ghreEstimator p.2 :=
    (normalizeL1_le_iff (H.fullUnnormWeights_pos H.ghreEstimator) p.1 p.2).mp hmem.2.2
  refine H.half_le_pairOrderProb_of_le hdof hmem.2.1 hle_unnorm fun hi hj ↦ ?_
  rcases hact with h1 | h2
  · exact absurd hi h1
  · exact absurd hj h2

/-- Under $r - k > 0$, every pair $(i, j)$ in $\mathrm{PSP}_{I_U \times I_U}(C)$ has order
probability at least $1 / 2$, so $1 / 2 \le \mathrm{lcPOI}_U(C)$. -/
theorem half_le_lcPOI_U (hdof : 0 < H.degreesOfFreedom)
    (hne : (H.pspPairs H.nonRefPairSet).Nonempty) :
    1 / 2 ≤ H.lcPOI H.nonRefPairSet hne :=
  H.half_le_lcPOI_of_subset_allActive hdof Finset.subset_union_left hne

theorem half_le_lcPOI_K (hdof : 0 < H.degreesOfFreedom)
    (hne : (H.pspPairs H.mixedPairSet).Nonempty) :
    1 / 2 ≤ H.lcPOI_K hne :=
  H.half_le_lcPOI_of_subset_allActive hdof Finset.subset_union_right hne

theorem half_le_lcPOI_UK (hdof : 0 < H.degreesOfFreedom)
    (hne : (H.pspPairs H.allActivePairSet).Nonempty) :
    1 / 2 ≤ H.lcPOI_UK hne :=
  H.half_le_lcPOI_of_subset_allActive hdof Subset.rfl hne

theorem half_le_alPOI_U (hdof : 0 < H.degreesOfFreedom)
    (hne : (H.pspPairs H.nonRefPairSet).Nonempty) :
    1 / 2 ≤ H.alPOI_U :=
  (H.half_le_lcPOI_U hdof hne).trans (H.lcPOI_le_alPOI H.nonRefPairSet hne)

end HREInstance

/-! ### Section 5.2: Tie Threshold, Tie Partition, and Tie Clustering Algorithm -/

/-- A ranking `rank : Fin n ≃ Fin n` sorts `w : Fin n → ℝ` in ascending order when
$w_{i_1} \le w_{i_2} \le \dots \le w_{i_n}$ (line 1266). -/
def IsSortedRanking {n : ℕ} (w : Fin n → ℝ) (rank : Fin n ≃ Fin n) : Prop :=
  Monotone (w ∘ rank)

theorem isSortedRanking_iff {n : ℕ} (w : Fin n → ℝ) (rank : Fin n ≃ Fin n) :
    IsSortedRanking w rank ↔ Monotone (w ∘ rank) := Iff.rfl

theorem exists_isSortedRanking {n : ℕ} (w : Fin n → ℝ) :
    ∃ rank : Fin n ≃ Fin n, IsSortedRanking w rank :=
  ⟨Tuple.sort w, Tuple.monotone_sort w⟩

/-- Definition 7 (line 1268): adjacent ranked pair $(a_{i_k}, a_{i_{k+1}})$ is a tied pair at
threshold $\delta$ if $w_{i_k} \le w_{i_{k+1}}$ and $P(a_{i_k} \prec a_{i_{k+1}}) < \delta$. -/
def IsTiedPair {n : ℕ} (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) (k : Fin (n - 1)) : Prop :=
  w (rank ⟨k.1, by omega⟩) ≤ w (rank ⟨k.1 + 1, by omega⟩) ∧
    P (rank ⟨k.1, by omega⟩) (rank ⟨k.1 + 1, by omega⟩) < δ

theorem isTiedPair_iff {n : ℕ} (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (rank : Fin n ≃ Fin n) (δ : ℝ) (k : Fin (n - 1)) :
    IsTiedPair P w rank δ k ↔
      w (rank ⟨k.1, by omega⟩) ≤ w (rank ⟨k.1 + 1, by omega⟩) ∧
        P (rank ⟨k.1, by omega⟩) (rank ⟨k.1 + 1, by omega⟩) < δ :=
  Iff.rfl

/-- Partition of `Fin n` represented as a list of nonempty pairwise disjoint finsets covering
every index `i : Fin n`. -/
def IsFinsetPartition (n : ℕ) (Q : List (Finset (Fin n))) : Prop :=
  (∀ B ∈ Q, B.Nonempty) ∧ Q.Pairwise Disjoint ∧ (∀ i : Fin n, ∃ B ∈ Q, i ∈ B)

theorem isFinsetPartition_iff (n : ℕ) (Q : List (Finset (Fin n))) :
    IsFinsetPartition n Q ↔
      (∀ B ∈ Q, B.Nonempty) ∧ Q.Pairwise Disjoint ∧ (∀ i : Fin n, ∃ B ∈ Q, i ∈ B) :=
  Iff.rfl

private lemma pairwise_disjoint_of_mem {n : ℕ} {Q : List (Finset (Fin n))}
    (hpw : Q.Pairwise Disjoint) {B₁ B₂ : Finset (Fin n)} (h₁ : B₁ ∈ Q) (h₂ : B₂ ∈ Q)
    (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ := by
  induction Q with
  | nil => contradiction
  | cons C Q' ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
      rcases List.mem_cons.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · exact hpw.1 _ h₂'
    · exact (hpw.1 _ h₁').symm
    · exact ih hpw.2 h₁' h₂'

private lemma mem_block_unique_of_pairwise {n : ℕ} {Q : List (Finset (Fin n))}
    (hpw : Q.Pairwise Disjoint) {B₁ B₂ : Finset (Fin n)} (h₁ : B₁ ∈ Q) (h₂ : B₂ ∈ Q)
    {i : Fin n} (hi₁ : i ∈ B₁) (hi₂ : i ∈ B₂) : B₁ = B₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (pairwise_disjoint_of_mem hpw h₁ h₂ hne) hi₁ hi₂

private lemma find?_eq_some_of_mem {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) {B : Finset (Fin n)} (hB : B ∈ Q) {i : Fin n} (hi : i ∈ B) :
    Q.find? (fun C ↦ decide (i ∈ C)) = some B := by
  rcases hfind : Q.find? (fun C ↦ decide (i ∈ C)) with _ | B₀
  · have hnone := List.find?_eq_none.mp hfind B hB
    simp [hi] at hnone
  · have hmem := List.find?_some hfind
    have hB₀ : B₀ ∈ Q := List.mem_of_find?_eq_some hfind
    have hi₀ : i ∈ B₀ := of_decide_eq_true hmem
    rw [mem_block_unique_of_pairwise hQ.2.1 hB₀ hB hi₀ hi]

/-- Definition 8 (line 1276): `Q` is a tie partition of `Fin n` if `Q` is a partition and any
adjacent ranked pair $(a_{i_k}, a_{i_{k+1}})$ with $w_{i_k} \le w_{i_{k+1}}$ lying in the
same cluster $B \in Q$ satisfies $P(a_{i_k} \prec a_{i_{k+1}}) < \delta$. -/
def IsTiePartition (n : ℕ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) (Q : List (Finset (Fin n))) : Prop :=
  IsFinsetPartition n Q ∧
    ∀ B ∈ Q, ∀ k : Fin (n - 1),
      rank ⟨k.1, by omega⟩ ∈ B → rank ⟨k.1 + 1, by omega⟩ ∈ B →
        w (rank ⟨k.1, by omega⟩) ≤ w (rank ⟨k.1 + 1, by omega⟩) →
          P (rank ⟨k.1, by omega⟩) (rank ⟨k.1 + 1, by omega⟩) < δ

theorem isTiePartition_iff (n : ℕ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (rank : Fin n ≃ Fin n) (δ : ℝ) (Q : List (Finset (Fin n))) :
    IsTiePartition n P w rank δ Q ↔
      IsFinsetPartition n Q ∧
        ∀ B ∈ Q, ∀ k : Fin (n - 1),
          rank ⟨k.1, by omega⟩ ∈ B → rank ⟨k.1 + 1, by omega⟩ ∈ B →
            w (rank ⟨k.1, by omega⟩) ≤ w (rank ⟨k.1 + 1, by omega⟩) →
              P (rank ⟨k.1, by omega⟩) (rank ⟨k.1 + 1, by omega⟩) < δ :=
  Iff.rfl

/-- Initial singleton partition $Q^{(0)}$ for Algorithm 1 (step 3, line 1311). -/
def initClusters {n : ℕ} (rank : Fin n ≃ Fin n) : List (Finset (Fin n)) :=
  List.ofFn fun idx : Fin n ↦ ({rank idx} : Finset (Fin n))

theorem initClusters_def {n : ℕ} (rank : Fin n ≃ Fin n) :
    initClusters rank = List.ofFn fun idx : Fin n ↦ ({rank idx} : Finset (Fin n)) := rfl

/-- Adjacent ranking index pairs $k \in \{0, \dots, n - 2\}$ sorted in ascending order of
$P(a_{i_k} \prec a_{i_{k+1}})$ via insertion sort (step 4, lines 1313–1315). -/
noncomputable def sortedAdjPairs {n : ℕ} (P : Fin n → Fin n → ℝ)
    (rank : Fin n ≃ Fin n) : List (Fin (n - 1)) :=
  @List.insertionSort (Fin (n - 1))
    (fun k₁ k₂ ↦
      P (rank ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 (Nat.sub_le n 1)⟩)
          (rank ⟨k₁.1 + 1, Nat.add_lt_of_lt_sub k₁.2⟩) ≤
        P (rank ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 (Nat.sub_le n 1)⟩)
          (rank ⟨k₂.1 + 1, Nat.add_lt_of_lt_sub k₂.2⟩))
    (Classical.decRel _) (List.finRange (n - 1))

theorem sortedAdjPairs_def {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n) :
    sortedAdjPairs P rank =
      @List.insertionSort (Fin (n - 1))
        (fun k₁ k₂ ↦
          P (rank ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 (Nat.sub_le n 1)⟩)
              (rank ⟨k₁.1 + 1, Nat.add_lt_of_lt_sub k₁.2⟩) ≤
            P (rank ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 (Nat.sub_le n 1)⟩)
              (rank ⟨k₂.1 + 1, Nat.add_lt_of_lt_sub k₂.2⟩))
        (Classical.decRel _) (List.finRange (n - 1)) := rfl

theorem sortedAdjPairs_sorted {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n) :
    (sortedAdjPairs P rank).Pairwise fun k₁ k₂ ↦
      P (rank ⟨k₁.1, by omega⟩) (rank ⟨k₁.1 + 1, by omega⟩) ≤
        P (rank ⟨k₂.1, by omega⟩) (rank ⟨k₂.1 + 1, by omega⟩) := by
  let r : Fin (n - 1) → Fin (n - 1) → Prop := fun k₁ k₂ ↦
    P (rank ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 (Nat.sub_le n 1)⟩)
        (rank ⟨k₁.1 + 1, Nat.add_lt_of_lt_sub k₁.2⟩) ≤
      P (rank ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 (Nat.sub_le n 1)⟩)
        (rank ⟨k₂.1 + 1, Nat.add_lt_of_lt_sub k₂.2⟩)
  have _ : Std.Total r := ⟨fun _ _ ↦ le_total _ _⟩
  have _ : IsTrans (Fin (n - 1)) r := ⟨fun _ _ _ ↦ le_trans⟩
  exact @List.pairwise_insertionSort (Fin (n - 1)) r (Classical.decRel _)
    _ _ (List.finRange (n - 1))

/-- Single merge step of Algorithm 1 (steps 5–6, lines 1316–1320): locate the blocks $B_1$ and
$B_2$ containing $a_{i_k}$ and $a_{i_{k+1}}$, and merge them into $B_1 \cup B_2$ iff
$B_1 \neq B_2$ and $P(a \prec b) < \delta$ for all $a \in B_1$ and $b \in B_2$. -/
noncomputable def tieClusterStep {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) (Q : List (Finset (Fin n))) (k : Fin (n - 1)) : List (Finset (Fin n)) :=
  let u := rank ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩
  let v := rank ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
  match Q.find? (fun B ↦ decide (u ∈ B)), Q.find? (fun B ↦ decide (v ∈ B)) with
  | some B₁, some B₂ =>
      @ite _ (B₁ ≠ B₂ ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, P a b < δ) (Classical.propDecidable _)
        ((B₁ ∪ B₂) :: Q.filter fun B ↦ decide (B ≠ B₁ ∧ B ≠ B₂)) Q
  | _, _ => Q

theorem tieClusterStep_def {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) (Q : List (Finset (Fin n))) (k : Fin (n - 1)) :
    tieClusterStep P rank δ Q k =
      let u := rank ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩
      let v := rank ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
      match Q.find? (fun B ↦ decide (u ∈ B)), Q.find? (fun B ↦ decide (v ∈ B)) with
      | some B₁, some B₂ =>
          @ite _ (B₁ ≠ B₂ ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, P a b < δ) (Classical.propDecidable _)
            ((B₁ ∪ B₂) :: Q.filter fun B ↦ decide (B ≠ B₁ ∧ B ≠ B₂)) Q
      | _, _ => Q := rfl

/-- Algorithm 1 (`Tie clustering`, lines 1305–1327): fold `tieClusterStep` over
`sortedAdjPairs P rank` starting from `initClusters rank`. -/
noncomputable def tieCluster {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) : List (Finset (Fin n)) :=
  (sortedAdjPairs P rank).foldl (tieClusterStep P rank δ) (initClusters rank)

theorem tieCluster_def {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n) (δ : ℝ) :
    tieCluster P rank δ =
      (sortedAdjPairs P rank).foldl (tieClusterStep P rank δ) (initClusters rank) := rfl

private def IsRankInterval {n : ℕ} (rank : Fin n ≃ Fin n) (B : Finset (Fin n)) : Prop :=
  ∀ p q m : Fin n, rank p ∈ B → rank q ∈ B → p ≤ m → m ≤ q → rank m ∈ B

private def TieClusterInv {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n) (δ : ℝ)
    (Q : List (Finset (Fin n))) : Prop :=
  IsFinsetPartition n Q ∧
    (∀ B ∈ Q, IsRankInterval rank B) ∧
    (∀ B ∈ Q, ∀ p q : Fin n, p < q → rank p ∈ B → rank q ∈ B → P (rank p) (rank q) < δ)

private lemma initClusters_inv {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n) (δ : ℝ) :
    TieClusterInv P rank δ (initClusters rank) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro B hB
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hB
    exact ⟨rank idx, Finset.mem_singleton_self _⟩
  · refine List.pairwise_ofFn.mpr fun i j hij ↦ ?_
    exact Finset.disjoint_singleton.mpr (rank.injective.ne hij.ne)
  · intro i
    refine ⟨{rank (rank.symm i)}, List.mem_ofFn.mpr ⟨rank.symm i, rfl⟩, ?_⟩
    simp
  · intro B hB p q m hp hq hpm hmq
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hB
    have hp' : p = idx := rank.injective (Finset.mem_singleton.mp hp)
    have hq' : q = idx := rank.injective (Finset.mem_singleton.mp hq)
    rw [hp'] at hpm
    rw [hq'] at hmq
    have hm : m = idx := le_antisymm hmq hpm
    rw [hm]
    exact Finset.mem_singleton_self _
  · intro B hB p q hpq hp hq
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hB
    have hp' : p = idx := rank.injective (Finset.mem_singleton.mp hp)
    have hq' : q = idx := rank.injective (Finset.mem_singleton.mp hq)
    rw [hp', hq'] at hpq
    exact absurd hpq (lt_irrefl _)

private lemma tieClusterStep_inv {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) {Q : List (Finset (Fin n))} (hinv : TieClusterInv P rank δ Q) (k : Fin (n - 1)) :
    TieClusterInv P rank δ (tieClusterStep P rank δ Q k) := by
  rcases hinv with ⟨hQ, hint, hlt⟩
  let k0 : Fin n := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩
  let k1 : Fin n := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
  obtain ⟨B₁, hB₁, hu⟩ := hQ.2.2 (rank k0)
  obtain ⟨B₂, hB₂, hv⟩ := hQ.2.2 (rank k1)
  have hf1 : Q.find? (fun B ↦ decide (rank k0 ∈ B)) = some B₁ :=
    find?_eq_some_of_mem hQ hB₁ hu
  have hf2 : Q.find? (fun B ↦ decide (rank k1 ∈ B)) = some B₂ :=
    find?_eq_some_of_mem hQ hB₂ hv
  dsimp only [tieClusterStep]
  rw [hf1, hf2]
  dsimp only
  split_ifs with hcond
  · rcases hcond with ⟨hne, halt⟩
    have hdisj : Disjoint B₁ B₂ := pairwise_disjoint_of_mem hQ.2.1 hB₁ hB₂ hne
    have hB1_le : ∀ p : Fin n, rank p ∈ B₁ → p.1 ≤ k.1 := by
      intro p hp
      by_contra hgt
      have hkp : k0 ≤ k1 := Nat.le_succ k.1
      have hkp2 : k1 ≤ p := by change k.1 + 1 ≤ p.1; omega
      have hv1 : rank k1 ∈ B₁ := hint B₁ hB₁ k0 p k1 hu hp hkp hkp2
      exact Finset.disjoint_left.mp hdisj hv1 hv
    have hB2_ge : ∀ q : Fin n, rank q ∈ B₂ → k.1 + 1 ≤ q.1 := by
      intro q hq
      by_contra hltq
      have hqk : q ≤ k0 := by change q.1 ≤ k.1; omega
      have hkk1 : k0 ≤ k1 := Nat.le_succ k.1
      have hu2 : rank k0 ∈ B₂ := hint B₂ hB₂ q k1 k0 hq hv hqk hkk1
      exact Finset.disjoint_left.mp hdisj hu hu2
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact ⟨rank k0, Finset.mem_union_left B₂ hu⟩
      · exact hQ.1 B (List.mem_of_mem_filter hB')
    · refine List.pairwise_cons.mpr ⟨fun B hB' ↦ ?_, hQ.2.1.filter _⟩
      have hBf := List.mem_filter.mp hB'
      have hne12 := of_decide_eq_true hBf.2
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact pairwise_disjoint_of_mem hQ.2.1 hB₁ hBf.1 hne12.1.symm
      · exact pairwise_disjoint_of_mem hQ.2.1 hB₂ hBf.1 hne12.2.symm
    · intro i
      obtain ⟨B, hBQ, hiB⟩ := hQ.2.2 i
      by_cases h1 : B = B₁
      · subst h1; exact ⟨B ∪ B₂, List.mem_cons_self, Finset.mem_union_left B₂ hiB⟩
      · by_cases h2 : B = B₂
        · subst h2; exact ⟨B₁ ∪ B, List.mem_cons_self, Finset.mem_union_right B₁ hiB⟩
        · refine ⟨B, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hBQ, ?_⟩), hiB⟩
          simp [h1, h2]
    · intro B hB p q m hp hq hpm hmq
      rcases List.mem_cons.mp hB with rfl | hB'
      · rcases Finset.mem_union.mp hp with hp1 | hp2 <;>
          rcases Finset.mem_union.mp hq with hq1 | hq2
        · exact Finset.mem_union_left B₂ (hint B₁ hB₁ p q m hp1 hq1 hpm hmq)
        · have hp_le : p.1 ≤ k.1 := hB1_le p hp1
          have hq_ge : k.1 + 1 ≤ q.1 := hB2_ge q hq2
          by_cases hm : m.1 ≤ k.1
          · exact Finset.mem_union_left B₂ (hint B₁ hB₁ p k0 m hp1 hu hpm hm)
          · exact Finset.mem_union_right B₁
              (hint B₂ hB₂ k1 q m hv hq2 (by change k.1 + 1 ≤ m.1; omega) hmq)
        · have hp_ge : k.1 + 1 ≤ p.1 := hB2_ge p hp2
          have hq_le : q.1 ≤ k.1 := hB1_le q hq1
          have hpq : p.1 ≤ q.1 := le_trans hpm hmq
          omega
        · exact Finset.mem_union_right B₁ (hint B₂ hB₂ p q m hp2 hq2 hpm hmq)
      · exact hint B (List.mem_of_mem_filter hB') p q m hp hq hpm hmq
    · intro B hB p q hpq hp hq
      rcases List.mem_cons.mp hB with rfl | hB'
      · rcases Finset.mem_union.mp hp with hp1 | hp2 <;>
          rcases Finset.mem_union.mp hq with hq1 | hq2
        · exact hlt B₁ hB₁ p q hpq hp1 hq1
        · exact halt (rank p) hp1 (rank q) hq2
        · have hp_ge : k.1 + 1 ≤ p.1 := hB2_ge p hp2
          have hq_le : q.1 ≤ k.1 := hB1_le q hq1
          have : p.1 < q.1 := hpq
          omega
        · exact hlt B₂ hB₂ p q hpq hp2 hq2
      · exact hlt B (List.mem_of_mem_filter hB') p q hpq hp hq
  · exact ⟨hQ, hint, hlt⟩

private lemma foldl_tieClusterStep_inv {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) (l : List (Fin (n - 1))) {Q : List (Finset (Fin n))}
    (hinv : TieClusterInv P rank δ Q) :
    TieClusterInv P rank δ (l.foldl (tieClusterStep P rank δ) Q) := by
  induction l generalizing Q with
  | nil => exact hinv
  | cons k ks ih => exact ih (tieClusterStep_inv P rank δ hinv k)

private lemma tieCluster_inv {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n) (δ : ℝ) :
    TieClusterInv P rank δ (tieCluster P rank δ) :=
  foldl_tieClusterStep_inv P rank δ (sortedAdjPairs P rank) (initClusters_inv P rank δ)

theorem tieCluster_isFinsetPartition {n : ℕ} (P : Fin n → Fin n → ℝ) (rank : Fin n ≃ Fin n)
    (δ : ℝ) : IsFinsetPartition n (tieCluster P rank δ) :=
  (tieCluster_inv P rank δ).1

theorem tieCluster_all_ordered_pairs_lt {n : ℕ} (P : Fin n → Fin n → ℝ)
    (rank : Fin n ≃ Fin n) (δ : ℝ) {B : Finset (Fin n)} (hB : B ∈ tieCluster P rank δ)
    {p q : Fin n} (hpq : p < q) (hp : rank p ∈ B) (hq : rank q ∈ B) :
    P (rank p) (rank q) < δ :=
  (tieCluster_inv P rank δ).2.2 B hB p q hpq hp hq

theorem tieCluster_isTiePartition {n : ℕ} (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (rank : Fin n ≃ Fin n) (δ : ℝ) :
    IsTiePartition n P w rank δ (tieCluster P rank δ) := by
  refine ⟨tieCluster_isFinsetPartition P rank δ, fun B hB k hk0 hk1 _ ↦ ?_⟩
  exact tieCluster_all_ordered_pairs_lt P rank δ hB (Nat.lt_succ_self k.1) hk0 hk1

/-- Cluster-averaged priority weight eq. (23) (line 1296): for `i` belonging to block `B ∈ Q`,
returns $(\sum_{j \in B} w_j) / |B|$ (defaulting to `w i` if `i` is not in any block of `Q`). -/
noncomputable def tieClusterWeights {n : ℕ} (Q : List (Finset (Fin n))) (w : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  match Q.find? (fun B ↦ decide (i ∈ B)) with
  | some B => (∑ j ∈ B, w j) / (B.card : ℝ)
  | none => w i

theorem tieClusterWeights_eq_of_block {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) (w : Fin n → ℝ) {B : Finset (Fin n)} (hB : B ∈ Q)
    {i : Fin n} (hi : i ∈ B) :
    tieClusterWeights Q w i = (∑ j ∈ B, w j) / (B.card : ℝ) := by
  simp [tieClusterWeights, find?_eq_some_of_mem hQ hB hi]

theorem tieClusterWeights_singleton {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) (w : Fin n → ℝ) {i : Fin n} (hmem : ({i} : Finset (Fin n)) ∈ Q) :
    tieClusterWeights Q w i = w i := by
  rw [tieClusterWeights_eq_of_block hQ w hmem (Finset.mem_singleton_self i)]
  simp

theorem tieClusterWeights_eq_of_mem {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) (w : Fin n → ℝ) {B : Finset (Fin n)} (hB : B ∈ Q)
    {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) :
    tieClusterWeights Q w i = tieClusterWeights Q w j := by
  rw [tieClusterWeights_eq_of_block hQ w hB hi, tieClusterWeights_eq_of_block hQ w hB hj]

private lemma partition_biUnion_eq_univ {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) : Q.toFinset.biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq, Finset.mem_univ, iff_true]
  exact hQ.2.2 i

private lemma partition_pairwiseDisjoint {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) : (Q.toFinset : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro B₁ h₁ B₂ h₂ hne
  rw [Finset.mem_coe, List.mem_toFinset] at h₁ h₂
  exact pairwise_disjoint_of_mem hQ.2.1 h₁ h₂ hne

theorem sum_tieClusterWeights_eq {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) (w : Fin n → ℝ) :
    ∑ i : Fin n, tieClusterWeights Q w i = ∑ i : Fin n, w i := by
  have huniv := partition_biUnion_eq_univ hQ
  have hdisj := partition_pairwiseDisjoint hQ
  calc
    ∑ i : Fin n, tieClusterWeights Q w i
      = ∑ i ∈ Q.toFinset.biUnion id, tieClusterWeights Q w i := by rw [huniv]
    _ = ∑ B ∈ Q.toFinset, ∑ i ∈ B, tieClusterWeights Q w i :=
        Finset.sum_biUnion hdisj
    _ = ∑ B ∈ Q.toFinset, ∑ i ∈ B, w i := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBQ : B ∈ Q := List.mem_toFinset.mp hB
        have hne : B.Nonempty := hQ.1 B hBQ
        have hc : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
        calc
          ∑ i ∈ B, tieClusterWeights Q w i
            = ∑ _i ∈ B, ((∑ j ∈ B, w j) / (B.card : ℝ)) :=
              Finset.sum_congr rfl fun i hi ↦ tieClusterWeights_eq_of_block hQ w hBQ hi
          _ = (B.card : ℝ) * ((∑ j ∈ B, w j) / (B.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ j ∈ B, w j := mul_div_cancel₀ _ hc
    _ = ∑ i ∈ Q.toFinset.biUnion id, w i := (Finset.sum_biUnion hdisj).symm
    _ = ∑ i : Fin n, w i := by rw [huniv]

theorem tieClusterWeights_pos {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i : Fin n) :
    0 < tieClusterWeights Q w i := by
  obtain ⟨B, hB, hi⟩ := hQ.2.2 i
  rw [tieClusterWeights_eq_of_block hQ w hB hi]
  exact div_pos (Finset.sum_pos (fun j _ ↦ hw j) ⟨i, hi⟩)
    (Nat.cast_pos.mpr (hQ.1 B hB).card_pos)

theorem tieClusterWeights_mono_clusters {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) (w : Fin n → ℝ) {B₁ B₂ : Finset (Fin n)}
    (hB₁ : B₁ ∈ Q) (hB₂ : B₂ ∈ Q) (hle : ∀ u ∈ B₁, ∀ v ∈ B₂, w u ≤ w v)
    {i j : Fin n} (hi : i ∈ B₁) (hj : j ∈ B₂) :
    tieClusterWeights Q w i ≤ tieClusterWeights Q w j := by
  rw [tieClusterWeights_eq_of_block hQ w hB₁ hi, tieClusterWeights_eq_of_block hQ w hB₂ hj]
  have hc₁ : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  have hc₂ : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
  rw [div_le_div_iff₀ hc₁ hc₂]
  have h1 : (∑ u ∈ B₁, w u) * (B₂.card : ℝ) = ∑ u ∈ B₁, ∑ _v ∈ B₂, w u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : (∑ v ∈ B₂, w v) * (B₁.card : ℝ) = ∑ _u ∈ B₁, ∑ v ∈ B₂, w v := by
    rw [mul_comm, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  exact Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hle u hu v hv

theorem normalizeL1_tieClusterWeights_eq {n : ℕ} {Q : List (Finset (Fin n))}
    (hQ : IsFinsetPartition n Q) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin n, w i = 1) :
    normalizeL1 (tieClusterWeights Q w) = tieClusterWeights Q w := by
  ext i
  have hpos := fun k ↦ (tieClusterWeights_pos hQ hw k).le
  change tieClusterWeights Q w i / l1Norm (tieClusterWeights Q w) = tieClusterWeights Q w i
  rw [l1Norm_eq_sum_of_nonneg hpos, sum_tieClusterWeights_eq hQ w, hsum, div_one]

end Papers.arxiv_2607_10038
