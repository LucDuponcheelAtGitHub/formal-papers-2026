module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v1), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07575.MeasureAndDimension

/-!
# Main Results and Section-by-Section Summary of `arXiv:2603.07575v2`

This module collects the unified theorem-level recalls and concluding observations across
Sections 1--4 of Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of
self-similar sets* (`arXiv:2603.07575v2`, `OPSSS.tex` through `\end{document}`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 1--2 recalls (`OPSSS.tex`, lines 73--160)**:
  - `Papers.arxiv_2603_07575.theoremA_kakeyaHornichMenon`: Kakeya--Hornich--Menon
    characterizations.
  - `Papers.arxiv_2603_07575.theoremB_guthrieNymannSaenz`: Guthrie--Nymann--Sáenz
    topological trichotomy and model M-Cantorval.
  - `Papers.arxiv_2603_07575.corollary1_nonKakeya`: non-Kakeya Cantor-or-Cantorval dichotomy.
  - `Papers.arxiv_2603_07575.hutchinson_attractor_unique`: uniqueness of the Hutchinson--Barnsley
    attractor for a finite contracting-similarity IFS.
  - `Papers.arxiv_2603_07575.theoremC_schief`: Schief's positive-measure interior and OSC
    theorem in dimension $1$.
- **Section 3 unified recalls and Guthrie--Nymann specialization ($l = 1$)**:
  - `Papers.arxiv_2603_07575.lemma2_coreInterval_subset`,
    `Papers.arxiv_2603_07575.corollary2_cantorval`,
    `Papers.arxiv_2603_07575.theorem1_measure_and_boundary_dimH`.
  - `Papers.arxiv_2603_07575.guthrieNymannCantorval`,
    `Papers.arxiv_2603_07575.guthrieNymannCantorval_eq`,
    `Papers.arxiv_2603_07575.corollary3_guthrieNymannCantorval`: Guthrie--Nymann Cantorval
    $K_1$ with $\mathcal{L}^1(K_1) = 1$ and $\dim_{\mathrm{H}}(\mathrm{fr}(K_1)) = \log 3 / \log 4$.
- **Section 4 OSC and interior open-witness observations (`OPSSS.tex`, lines 370--378)**:
  - `Papers.arxiv_2603_07575.satisfiesSOSC_cantorvalIFS`,
    `Papers.arxiv_2603_07575.satisfiesOSC_cantorvalIFS`,
    `Papers.arxiv_2603_07575.cantorvalIFS_image_interior_subset`,
    `Papers.arxiv_2603_07575.pairwise_disjoint_cantorvalIFS_image_interior`,
    `Papers.arxiv_2603_07575.isOSCWitness_interior_cantorvalSet`,
    `Papers.arxiv_2603_07575.section4_osc_observations`.
- **Unified summary and concrete $l = 1$ non-vacuity witness**:
  - `Papers.arxiv_2603_07575.cantorvalSet_summary`,
    `Papers.arxiv_2603_07575.guthrieNymann_nonvacuity_witness`.

## Source correspondence

- `arXiv:2603.07575v2`, Section 1 (`\label{KHM}`,
  lines 85--113): `Papers.arxiv_2603_07575.theoremA_kakeyaHornichMenon`,
  `Papers.arxiv_2603_07575.theoremB_guthrieNymannSaenz`,
  `Papers.arxiv_2603_07575.corollary1_nonKakeya`.
- `arXiv:2603.07575v2`, Section 2 (Hutchinson uniqueness and `\label{T:Schief}`, lines 125--160):
  `Papers.arxiv_2603_07575.hutchinson_attractor_unique`,
  `Papers.arxiv_2603_07575.theoremC_schief`.
- `arXiv:2603.07575v2`, Section 3 (`\label{LM1}`, Cantorval corollary, and
  Guthrie--Nymann corollary, lines 196--368):
  `Papers.arxiv_2603_07575.lemma2_coreInterval_subset`,
  `Papers.arxiv_2603_07575.corollary2_cantorval`,
  `Papers.arxiv_2603_07575.theorem1_measure_and_boundary_dimH`,
  `Papers.arxiv_2603_07575.corollary3_guthrieNymannCantorval`.
- `arXiv:2603.07575v2`, Section 4 (OSC via Schief and interior open-witness observations,
  lines 370--378): `Papers.arxiv_2603_07575.satisfiesSOSC_cantorvalIFS`,
  `Papers.arxiv_2603_07575.satisfiesOSC_cantorvalIFS`,
  `Papers.arxiv_2603_07575.cantorvalIFS_image_interior_subset`,
  `Papers.arxiv_2603_07575.pairwise_disjoint_cantorvalIFS_image_interior`,
  `Papers.arxiv_2603_07575.isOSCWitness_interior_cantorvalSet`,
  `Papers.arxiv_2603_07575.section4_osc_observations`.

## Formalization notes

All unified statements in this module hold verbatim under $l \ge 1$ (with the $l = 1$ witness
satisfying all hypotheses jointly); see `Papers/arxiv_2603_07575/README.md` for minor proof-step
indexing and boundary clarifications.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter MeasureTheory Metric PaperLib Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Background Recalls for Sections 1--2 (`OPSSS.tex`, lines 73--160) -/

section SectionOneAndTwoRecalls

/-- Theorem A (`\label{KHM}`, Kakeya--Hornich--Menon): for a positive, non-increasing, summable
real series $\sum u_n$, `Real.achievementSet u` is a finite union of closed intervals iff
$u_n \le U_n$ eventually, equals $[0, \sum u_n]$ iff $u_n \le U_n$ for all $n$, and is
homeomorphic to `cantorSet` whenever $U_n < u_n$ eventually. -/
theorem theoremA_kakeyaHornichMenon {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_anti : Antitone u) (hu_sum : Summable u) :
    (Real.IsFiniteUnionClosedIntervals (Real.achievementSet u) ↔
        ∀ᶠ n in atTop, u n ≤ Real.seriesTail u n) ∧
      (Real.achievementSet u = Set.Icc 0 (∑' n, u n) ↔
        ∀ n, u n ≤ Real.seriesTail u n) ∧
      ((∀ᶠ n in atTop, Real.seriesTail u n < u n) →
        Nonempty (↥(Real.achievementSet u) ≃ₜ cantorSet)) :=
  ⟨Real.isFiniteUnionClosedIntervals_achievementSet_iff hu_pos hu_anti hu_sum,
    Real.achievementSet_eq_Icc_iff hu_pos hu_anti hu_sum,
    Real.nonempty_homeomorph_cantorSet_of_eventually_seriesTail_lt hu_pos hu_anti hu_sum⟩

/-- Theorem B (`\label{Classification}`, Guthrie--Nymann--Sáenz): the achievement set of any
positive convergent series is a finite union of closed intervals, homeomorphic to `cantorSet`, or
an M-Cantorval (homeomorphic to `Real.modelCantorval`). -/
theorem theoremB_guthrieNymannSaenz {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) :
    (Real.IsFiniteUnionClosedIntervals (Real.achievementSet u) ∨
        Nonempty (↥(Real.achievementSet u) ≃ₜ cantorSet) ∨
        Real.IsMCantorval (Real.achievementSet u)) ∧
      Real.modelCantorval = cantorSet ∪ ⋃ k : ℕ, Real.cantorGapStage (2 * k) ∧
      Real.modelCantorval = Set.Icc 0 1 \ ⋃ k : ℕ, Real.cantorGapStage (2 * k + 1) :=
  ⟨Real.achievementSet_trichotomy hu_pos hu_sum,
    Real.modelCantorval_def,
    Real.modelCantorval_eq_Icc_diff⟩

/-- Corollary 1: if a positive, non-increasing, summable series fails
Kakeya's condition, its achievement set is either homeomorphic to `cantorSet` or an
M-Cantorval. -/
theorem corollary1_nonKakeya {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u)
    (hu_sum : Summable u) (hK : ¬ Real.SatisfiesKakeyaCondition u) :
    Nonempty (↥(Real.achievementSet u) ≃ₜ cantorSet) ∨
      Real.IsMCantorval (Real.achievementSet u) :=
  Real.homeomorph_cantorSet_or_isMCantorval_of_not_satisfiesKakeyaCondition
    hu_pos hu_anti hu_sum hK

/-- Hutchinson's theorem: any finite system of contracting similarities on a nonempty complete
metric space admits a unique nonempty compact fixed point for `Dynamics.hutchinsonOp`. -/
theorem hutchinson_attractor_unique {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {r : ι → ℝ} {S : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) :
    ∃! G : TopologicalSpace.NonemptyCompacts X,
      hutchinsonOp S (isHyperbolicIFS_of_isContractingSimilarity hsim).continuous G = G :=
  existsUnique_fixedPoint_hutchinsonOp (isHyperbolicIFS_of_isContractingSimilarity hsim)

/-- Theorem C (`\label{T:Schief}`, Schief): if a finite system of contracting similarities on
$\mathbb{R}$ has similarity dimension $1$ and positive-Lebesgue-measure attractor, then its
attractor has nonempty interior and the system satisfies the Open Set Condition. -/
theorem theoremC_schief {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (S i)) (hdim : similarityDim r = 1)
    (hvol : 0 < volume ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    (interior ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)).Nonempty ∧
      SatisfiesOSC S :=
  ⟨nonempty_interior_attractor_of_similarityDim_eq_one hsim hdim hvol,
    satisfiesOSC_of_volume_attractor_pos_of_similarityDim_eq_one hsim hdim hvol⟩

end SectionOneAndTwoRecalls

/-! ### Section 2: Unified Section 3 Results and Guthrie--Nymann Cantorval ($l = 1$) -/

section SectionThreeAndGuthrieNymann

/-- Lemma 2: the central core interval $I_l = [2l / (2l + 1), 1]$ is contained in
`Papers.arxiv_2603_07575.cantorvalSet l`. -/
theorem lemma2_coreInterval_subset (l : ℕ) : cantorvalCoreInterval l ⊆ cantorvalSet l :=
  cantorvalCoreInterval_subset_cantorvalSet l

/-- Corollary 2: for every $l \ge 1$, `Papers.arxiv_2603_07575.cantorvalSet l` is an
M-Cantorval. -/
theorem corollary2_cantorval {l : ℕ} (hl : 1 ≤ l) : Real.IsMCantorval (cantorvalSet l) :=
  isMCantorval_cantorvalSet hl

/-- Theorem 1: for every $l \ge 1$, $K_l$ and $\mathrm{int}(K_l)$ have Lebesgue
measure $1$, $\mathrm{fr}(K_l)$ has Lebesgue measure $0$, $\mathrm{int}(K_l)$ is a countable
pairwise-disjoint union of bounded open intervals of total length $1$, and
$\dim_{\mathrm{H}}(\mathrm{fr}(K_l)) =
  \log(2l + 1) / \log(2l + 2) \in (0, 1) \setminus \mathbb{Z}$. -/
theorem theorem1_measure_and_boundary_dimH {l : ℕ} (hl : 1 ≤ l) :
    volume (cantorvalSet l) = 1 ∧
      volume (interior (cantorvalSet l)) = 1 ∧
      volume (frontier (cantorvalSet l)) = 0 ∧
      (∃ (a b : Word (OuterPieceIndex l) → ℝ),
        (∀ w, a w < b w) ∧
        interior (cantorvalSet l) = ⋃ w, Set.Ioo (a w) (b w) ∧
        (Pairwise fun w₁ w₂ ↦ Disjoint (Set.Ioo (a w₁) (b w₁)) (Set.Ioo (a w₂) (b w₂))) ∧
        HasSum (fun w ↦ b w - a w) 1) ∧
      dimH (frontier (cantorvalSet l)) =
        ENNReal.ofReal (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)) ∧
      (0 < dimH (frontier (cantorvalSet l)) ∧ dimH (frontier (cantorvalSet l)) < 1) ∧
      (∀ m : ℤ, (dimH (frontier (cantorvalSet l))).toReal ≠ (m : ℝ)) :=
  ⟨volume_cantorvalSet l,
    volume_interior_cantorvalSet hl,
    volume_frontier_cantorvalSet hl,
    interior_cantorvalSet_eq_iUnion_openIntervals hl,
    dimH_frontier_cantorvalSet hl,
    ⟨dimH_frontier_cantorvalSet_pos hl, dimH_frontier_cantorvalSet_lt_one hl⟩,
    toReal_dimH_frontier_cantorvalSet_ne_intCast hl⟩

/-- The Guthrie--Nymann Cantorval $K_1$, obtained by specializing
`Papers.arxiv_2603_07575.cantorvalSet` to $l = 1$. -/
def guthrieNymannCantorval : Set ℝ := cantorvalSet 1

lemma guthrieNymannCantorval_def : guthrieNymannCantorval = cantorvalSet 1 := by rfl

/-- Explicit $4$-adic expansion of `Papers.arxiv_2603_07575.guthrieNymannCantorval` with digit
set $\{0, 2, 3, 5\}$. -/
theorem guthrieNymannCantorval_eq :
    guthrieNymannCantorval =
      {x : ℝ | ∃ ε : ℕ → ℕ, (∀ n, ε n ∈ ({0, 2, 3, 5} : Set ℕ)) ∧
        x = ∑' n : ℕ, (ε n : ℝ) / ((4 : ℝ) ^ (n + 1))} := by
  rw [guthrieNymannCantorval_def, cantorvalSet_def]
  ext x
  simp only [mem_ofPred_eq, cantorvalDigitFinset_one]
  norm_num [Finset.mem_insert, Finset.mem_singleton]

/-- `Papers.arxiv_2603_07575.guthrieNymannCantorval` is an M-Cantorval. -/
theorem isMCantorval_guthrieNymannCantorval : Real.IsMCantorval guthrieNymannCantorval := by
  rw [guthrieNymannCantorval_def]
  exact isMCantorval_cantorvalSet le_rfl

/-- The Lebesgue measure of `Papers.arxiv_2603_07575.guthrieNymannCantorval` equals $1$. -/
theorem volume_guthrieNymannCantorval : volume guthrieNymannCantorval = 1 := by
  rw [guthrieNymannCantorval_def]
  exact volume_cantorvalSet 1

/-- The Lebesgue measure of `interior guthrieNymannCantorval` equals $1$. -/
theorem volume_interior_guthrieNymannCantorval : volume (interior guthrieNymannCantorval) = 1 := by
  rw [guthrieNymannCantorval_def]
  exact volume_interior_cantorvalSet le_rfl

/-- The Lebesgue measure of `frontier guthrieNymannCantorval` equals $0$. -/
theorem volume_frontier_guthrieNymannCantorval : volume (frontier guthrieNymannCantorval) = 0 := by
  rw [guthrieNymannCantorval_def]
  exact volume_frontier_cantorvalSet le_rfl

/-- The Hausdorff dimension of `frontier guthrieNymannCantorval` equals
$\log 3 / \log 4$. -/
theorem dimH_frontier_guthrieNymannCantorval :
    dimH (frontier guthrieNymannCantorval) = ENNReal.ofReal (Real.log 3 / Real.log 4) := by
  rw [guthrieNymannCantorval_def, dimH_frontier_cantorvalSet le_rfl]
  norm_num

/-- Corollary 3 (Guthrie--Nymann Cantorval): $K_1 = \{\sum_{n \ge 1} \varepsilon_n / 4^n :
\varepsilon_n \in \{0, 2, 3, 5\}\}$ is an M-Cantorval of Lebesgue measure $1$ whose boundary has
Hausdorff dimension $\log 3 / \log 4$. -/
theorem corollary3_guthrieNymannCantorval :
    guthrieNymannCantorval =
        {x : ℝ | ∃ ε : ℕ → ℕ, (∀ n, ε n ∈ ({0, 2, 3, 5} : Set ℕ)) ∧
          x = ∑' n : ℕ, (ε n : ℝ) / ((4 : ℝ) ^ (n + 1))} ∧
      Real.IsMCantorval guthrieNymannCantorval ∧
      volume guthrieNymannCantorval = 1 ∧
      volume (interior guthrieNymannCantorval) = 1 ∧
      volume (frontier guthrieNymannCantorval) = 0 ∧
      dimH (frontier guthrieNymannCantorval) = ENNReal.ofReal (Real.log 3 / Real.log 4) :=
  ⟨guthrieNymannCantorval_eq,
    isMCantorval_guthrieNymannCantorval,
    volume_guthrieNymannCantorval,
    volume_interior_guthrieNymannCantorval,
    volume_frontier_guthrieNymannCantorval,
    dimH_frontier_guthrieNymannCantorval⟩

end SectionThreeAndGuthrieNymann

/-! ### Section 3: Section 4 OSC and Interior Open-Witness Observations (`OPSSS.tex`,
  lines 370--378) -/

section SectionFourObservations

/-- For every $l \in \mathbb{N}$, `Papers.arxiv_2603_07575.cantorvalIFS l` satisfies the
Strong Open Set Condition relative to `Papers.arxiv_2603_07575.cantorvalSet l`. -/
theorem satisfiesSOSC_cantorvalIFS (l : ℕ) : SatisfiesSOSC (cantorvalIFS l) (cantorvalSet l) := by
  rw [cantorvalSet_eq_attractor l]
  refine satisfiesSOSC_of_nonempty_interior_attractor (isContractingSimilarity_cantorvalIFS l)
    (sum_ratio_cantorvalIFS l) ?_
  rw [← cantorvalSet_eq_attractor l]
  exact nonempty_interior_cantorvalSet l

/-- For every $l \in \mathbb{N}$, `Papers.arxiv_2603_07575.cantorvalIFS l` satisfies the Open
Set Condition (deduced via Schief's theorem `Papers.arxiv_2603_07575.theoremC_schief` from
similarity dimension $1$ and positive attractor measure). -/
theorem satisfiesOSC_cantorvalIFS (l : ℕ) : SatisfiesOSC (cantorvalIFS l) :=
  (theoremC_schief (isContractingSimilarity_cantorvalIFS l) (similarityDim_cantorvalIFS l)
    (by rw [← cantorvalSet_eq_attractor l, volume_cantorvalSet l]; exact zero_lt_one)).2

/-- Each branch of `Papers.arxiv_2603_07575.cantorvalIFS l` maps `interior (cantorvalSet l)`
into `interior (cantorvalSet l)`. -/
theorem cantorvalIFS_image_interior_subset (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalIFS l i '' interior (cantorvalSet l) ⊆ interior (cantorvalSet l) := by
  refine interior_maximal ((image_mono interior_subset).trans (image_cantorvalIFS_subset l i)) ?_
  simpa [wordMap_singleton] using
    IsContractingSimilarity.isOpen_wordMap_image
      (isContractingSimilarity_cantorvalIFS l) [i] isOpen_interior

/-- The images $\psi_i(\mathrm{int}(K_l))$ under distinct branches of
`Papers.arxiv_2603_07575.cantorvalIFS l` are pairwise disjoint. -/
theorem pairwise_disjoint_cantorvalIFS_image_interior (l : ℕ) :
    Pairwise fun i j : Fin (2 * l + 2) ↦
      Disjoint (cantorvalIFS l i '' interior (cantorvalSet l))
        (cantorvalIFS l j '' interior (cantorvalSet l)) := by
  classical
  intro i j hij
  by_contra hnot
  obtain ⟨w, hw⟩ := Set.not_disjoint_iff_nonempty_inter.mp hnot
  have hopen_i : IsOpen (cantorvalIFS l i '' interior (cantorvalSet l)) := by
    simpa [wordMap_singleton] using
      IsContractingSimilarity.isOpen_wordMap_image
        (isContractingSimilarity_cantorvalIFS l) [i] isOpen_interior
  have hopen_j : IsOpen (cantorvalIFS l j '' interior (cantorvalSet l)) := by
    simpa [wordMap_singleton] using
      IsContractingSimilarity.isOpen_wordMap_image
        (isContractingSimilarity_cantorvalIFS l) [j] isOpen_interior
  have hpos_inter :
      0 < volume (cantorvalIFS l i '' cantorvalSet l ∩ cantorvalIFS l j '' cantorvalSet l) :=
    ((hopen_i.inter hopen_j).measure_pos volume ⟨w, hw⟩).trans_le
      (measure_mono (inter_subset_inter (image_mono interior_subset) (image_mono interior_subset)))
  let A : Fin (2 * l + 2) → Set ℝ := fun k ↦ cantorvalIFS l k '' cantorvalSet l
  have hcov : cantorvalSet l ⊆ (A i ∪ A j) ∪ ⋃ k ∈ (Finset.univ.erase i).erase j, A k := by
    conv_lhs => rw [← iUnion_image_cantorvalIFS l]
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hki : k = i
    · subst hki; exact Or.inl (Or.inl hk)
    · by_cases hkj : k = j
      · subst hkj; exact Or.inl (Or.inr hk)
      · exact Or.inr (mem_iUnion₂.mpr ⟨k,
          Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩, hk⟩)
  have hvol_k : ∀ k : Fin (2 * l + 2),
      volume (A k) = ENNReal.ofReal (1 / (2 * l + 2 : ℝ)) := fun k ↦ by
    dsimp [A]
    have hm := IsContractingSimilarity.volume_wordMap_image
      (isContractingSimilarity_cantorvalIFS l) [k] (cantorvalSet l)
    simpa [wordMap_singleton, wordProd_singleton, volume_cantorvalSet l] using hm
  have hsum_vol : ∑ k : Fin (2 * l + 2), volume (A k) = 1 := by
    simp_rw [hvol_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hne : (2 * l + 2 : ℝ) ≠ 0 := by positivity
    rw [show ((2 * l + 2 : ℕ) : ℝ) * (1 / (2 * l + 2 : ℝ)) = 1 by push_cast; field_simp,
      ENNReal.ofReal_one]
  let R := (Finset.univ.erase i).erase j
  have hsum_split : volume (A i) + volume (A j) + ∑ k ∈ R, volume (A k) = 1 := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin (2 * l + 2))).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← hsum_vol]
    dsimp only [R]
    rw [add_assoc,
      Finset.add_sum_erase ((Finset.univ : Finset (Fin (2 * l + 2))).erase i)
        (fun k ↦ volume (A k)) hj_mem,
      Finset.add_sum_erase Finset.univ (fun k ↦ volume (A k)) (Finset.mem_univ i)]
  have hj_meas : MeasurableSet (A j) :=
    ((isCompact_cantorvalSet l).image
      (isContractingSimilarity_cantorvalIFS l j).continuous).isClosed.measurableSet
  have hle1 : 1 ≤ volume (A i ∪ A j) + ∑ k ∈ R, volume (A k) := by
    rw [← volume_cantorvalSet l]
    exact (measure_mono hcov).trans <| (measure_union_le _ _).trans <|
      add_le_add le_rfl (measure_biUnion_finset_le R A)
  have hineq : 1 + volume (A i ∩ A j) ≤ 1 := by
    calc (1 : ℝ≥0∞) + volume (A i ∩ A j)
        ≤ (volume (A i ∪ A j) + ∑ k ∈ R, volume (A k)) + volume (A i ∩ A j) :=
          add_le_add hle1 le_rfl
      _ = (volume (A i ∪ A j) + volume (A i ∩ A j)) + ∑ k ∈ R, volume (A k) := by ac_rfl
      _ = volume (A i) + volume (A j) + ∑ k ∈ R, volume (A k) := by
          rw [measure_union_add_inter (A i) hj_meas]
      _ = 1 := hsum_split
  have hinter_fin : volume (A i ∩ A j) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cantorvalSet l]; exact ENNReal.one_ne_top)
      ((measure_mono inter_subset_left).trans (measure_mono (image_cantorvalIFS_subset l i)))
  have hto := ENNReal.toReal_mono ENNReal.one_ne_top hineq
  rw [ENNReal.toReal_add ENNReal.one_ne_top hinter_fin, ENNReal.toReal_one] at hto
  linarith [ENNReal.toReal_pos hpos_inter.ne' hinter_fin]

/-- `interior (cantorvalSet l)` serves directly as a bounded nonempty open witness for the Open
Set Condition of `Papers.arxiv_2603_07575.cantorvalIFS l`. -/
theorem isOSCWitness_interior_cantorvalSet (l : ℕ) :
    IsOpen (interior (cantorvalSet l)) ∧
      Bornology.IsBounded (interior (cantorvalSet l)) ∧
      (interior (cantorvalSet l)).Nonempty ∧
      (∀ i : Fin (2 * l + 2),
        cantorvalIFS l i '' interior (cantorvalSet l) ⊆ interior (cantorvalSet l)) ∧
      Pairwise fun i j : Fin (2 * l + 2) ↦
        Disjoint (cantorvalIFS l i '' interior (cantorvalSet l))
          (cantorvalIFS l j '' interior (cantorvalSet l)) :=
  ⟨isOpen_interior,
    (isCompact_cantorvalSet l).isBounded.subset interior_subset,
    nonempty_interior_cantorvalSet l,
    cantorvalIFS_image_interior_subset l,
    pairwise_disjoint_cantorvalIFS_image_interior l⟩

/-- Section 4 observations (`OPSSS.tex`, lines 370--378): $\Psi_l$ has similarity dimension $1$,
satisfies SOSC and OSC, and has $\mathrm{int}(K_l)$ as an explicit open-set witness. -/
theorem section4_osc_observations (l : ℕ) :
    similarityDim (fun _ : Fin (2 * l + 2) ↦ 1 / (2 * l + 2 : ℝ)) = 1 ∧
      SatisfiesSOSC (cantorvalIFS l) (cantorvalSet l) ∧
      SatisfiesOSC (cantorvalIFS l) ∧
      IsOpen (interior (cantorvalSet l)) ∧
      Bornology.IsBounded (interior (cantorvalSet l)) ∧
      (interior (cantorvalSet l)).Nonempty ∧
      (∀ i : Fin (2 * l + 2),
        cantorvalIFS l i '' interior (cantorvalSet l) ⊆ interior (cantorvalSet l)) ∧
      Pairwise fun i j : Fin (2 * l + 2) ↦
        Disjoint (cantorvalIFS l i '' interior (cantorvalSet l))
          (cantorvalIFS l j '' interior (cantorvalSet l)) :=
  ⟨similarityDim_cantorvalIFS l,
    satisfiesSOSC_cantorvalIFS l,
    satisfiesOSC_cantorvalIFS l,
    isOSCWitness_interior_cantorvalSet l⟩

end SectionFourObservations

/-! ### Section 4: Joint Summary and Concrete $l = 1$ Non-Vacuity Witness -/

section SummaryAndNonVacuity

/-- Joint summary of all main topological, metric, fractal, and OSC properties of $K_l$ for
$l \ge 1$. -/
theorem cantorvalSet_summary {l : ℕ} (hl : 1 ≤ l) :
    Real.IsMCantorval (cantorvalSet l) ∧
      Perfect (cantorvalSet l) ∧
      cantorvalCoreInterval l ⊆ cantorvalSet l ∧
      volume (cantorvalSet l) = 1 ∧
      volume (interior (cantorvalSet l)) = 1 ∧
      volume (frontier (cantorvalSet l)) = 0 ∧
      dimH (frontier (cantorvalSet l)) =
        ENNReal.ofReal (Real.log (2 * l + 1 : ℝ) / Real.log (2 * l + 2 : ℝ)) ∧
      (0 < dimH (frontier (cantorvalSet l)) ∧ dimH (frontier (cantorvalSet l)) < 1) ∧
      (∀ m : ℤ, (dimH (frontier (cantorvalSet l))).toReal ≠ (m : ℝ)) ∧
      SatisfiesSOSC (cantorvalIFS l) (cantorvalSet l) ∧
      SatisfiesOSC (cantorvalIFS l) ∧
      similarityDim (fun _ : Fin (2 * l + 2) ↦ 1 / (2 * l + 2 : ℝ)) = 1 :=
  ⟨isMCantorval_cantorvalSet hl,
    perfect_cantorvalSet l,
    cantorvalCoreInterval_subset_cantorvalSet l,
    volume_cantorvalSet l,
    volume_interior_cantorvalSet hl,
    volume_frontier_cantorvalSet hl,
    dimH_frontier_cantorvalSet hl,
    ⟨dimH_frontier_cantorvalSet_pos hl, dimH_frontier_cantorvalSet_lt_one hl⟩,
    toReal_dimH_frontier_cantorvalSet_ne_intCast hl,
    satisfiesSOSC_cantorvalIFS l,
    satisfiesOSC_cantorvalIFS l,
    similarityDim_cantorvalIFS l⟩

/-- Concrete $l = 1$ non-vacuity witness jointly inhabiting every standing hypothesis and main
conclusion of `arXiv:2603.07575v2`. -/
theorem guthrieNymann_nonvacuity_witness :
    (1 : ℕ) ≤ 1 ∧
      Real.IsMCantorval (cantorvalSet 1) ∧
      Perfect (cantorvalSet 1) ∧
      volume (cantorvalSet 1) = 1 ∧
      volume (interior (cantorvalSet 1)) = 1 ∧
      volume (frontier (cantorvalSet 1)) = 0 ∧
      dimH (frontier (cantorvalSet 1)) = ENNReal.ofReal (Real.log 3 / Real.log 4) ∧
      SatisfiesSOSC (cantorvalIFS 1) (cantorvalSet 1) ∧
      SatisfiesOSC (cantorvalIFS 1) ∧
      similarityDim (fun _ : Fin (2 * 1 + 2) ↦ 1 / (2 * 1 + 2 : ℝ)) = 1 :=
  ⟨le_rfl,
    isMCantorval_cantorvalSet le_rfl,
    perfect_cantorvalSet 1,
    volume_cantorvalSet 1,
    volume_interior_cantorvalSet le_rfl,
    volume_frontier_cantorvalSet le_rfl,
    by rw [dimH_frontier_cantorvalSet le_rfl]; norm_num,
    satisfiesSOSC_cantorvalIFS 1,
    satisfiesOSC_cantorvalIFS 1,
    by simpa only [Nat.cast_one] using similarityDim_cantorvalIFS 1⟩

end SummaryAndNonVacuity

end Papers.arxiv_2603_07575
