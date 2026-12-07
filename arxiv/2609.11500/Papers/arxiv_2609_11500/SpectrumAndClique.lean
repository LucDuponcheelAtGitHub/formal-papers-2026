module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Adamczewski, William F. Klostermeyer,
   "A Counterexample to an Eternal Domination Conjecture", arXiv:2609.11500v1,
   https://arxiv.org/abs/2609.11500v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SpectralGraph.SrgCliqueBound
public import PaperLib.InformationTheory.Coding.CosetGraphSRG

/-!
# Spectrum, Domination Number, and Clique Bounds for the Berlekamp–van Lint–Seidel Complement

Formalization of Section 3 (`lines 169–199`) of Tom Adamczewski and William F. Klostermeyer,
*A Counterexample to an Eternal Domination Conjecture* (`arXiv:2609.11500v1`), specialized uniformly
across all twelve coordinate punctures `i : Fin 12` of the extended ternary Golay code:

1. **The Berlekamp–van Lint–Seidel graph `H = bvsGraph i` and its complement
   `G = bvsComplGraph i`**: strongly regular graphs `SRG(243, 22, 1, 2)` and
   `SRG(243, 220, 199, 200)` on the `243` cosets of the `[11, 6, 5]_3` punctured ternary Golay
   code.
2. **Domination number $\gamma(G) = 3$**: no subset of cardinality at most `2` dominates `G`
   (because any pair of distinct vertices in `H` shares `1` or `2` common neighbors), while any
   triangle `{0, s₁, s₂}` coming from a single coordinate in `H` dominates `G` (since `ℓ(H) = 1`),
   yielding `(bvsComplGraph i).dominationNumber = 3`.
3. **Adjacency spectrum**: exact SRG eigenvalues `220`, `4`, `-5` with multiplicities `1`, `110`,
   and `132`, `spectrumMultiset`, `HasThreeEigenvalues 220 4 (-5)`, and least eigenvalue `-5`.
4. **Delsarte–Hoffman clique bound and clique-cover lower bound**:
   $\omega(G) = \alpha(H) \le 1 - 220 / (-5) = 45$, whence $243 \le 45\,\theta(G)$ implies
   $6 \le \theta(G)$ (and hence $5 \le \theta(G)$).

## Main declarations

- **Graph wrappers & SRG parameters**: `Papers.arxiv_2609_11500.bvsGraph`,
  `Papers.arxiv_2609_11500.bvsGraph_def`,
  `Papers.arxiv_2609_11500.bvsComplGraph`, `Papers.arxiv_2609_11500.bvsComplGraph_def`,
  `Papers.arxiv_2609_11500.bvsGraph_adj_iff`,
  `Papers.arxiv_2609_11500.bvsGraph_adj_iff_exists_single`,
  `Papers.arxiv_2609_11500.bvsComplGraph_adj_iff`,
  `Papers.arxiv_2609_11500.bvsComplGraph_adj_iff_not_adj`,
  `Papers.arxiv_2609_11500.bvsGraph_card`,
  `Papers.arxiv_2609_11500.bvsComplGraph_card`, `Papers.arxiv_2609_11500.bvsGraph_connected`,
  `Papers.arxiv_2609_11500.bvsGraph_diam`,
  `Papers.arxiv_2609_11500.bvsGraph_isSRGWith`,
  `Papers.arxiv_2609_11500.bvsComplGraph_isSRGWith`,
  `Papers.arxiv_2609_11500.bvsComplGraph_connected`,
  `Papers.arxiv_2609_11500.bvsComplGraph_isRegular`,
  `Papers.arxiv_2609_11500.not_bvsComplGraph_isSRGWith_198`.
- **Domination number**:
  `Papers.arxiv_2609_11500.not_isDominatingSet_bvsComplGraph_of_card_le_two`,
  `Papers.arxiv_2609_11500.bvsComplGraph_triangle_dominates`,
  `Papers.arxiv_2609_11500.dominationNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.eleven_le_dominationNumber_bvsGraph`.
- **Spectrum**: `Papers.arxiv_2609_11500.srgDiscriminant_22_1_2`,
  `Papers.arxiv_2609_11500.srgEigPos_22_1_2`,
  `Papers.arxiv_2609_11500.srgEigNeg_22_1_2`, `Papers.arxiv_2609_11500.srgEigPos_220_199_200`,
  `Papers.arxiv_2609_11500.srgEigNeg_220_199_200`,
  `Papers.arxiv_2609_11500.hasThreeEigenvalues_bvsGraph`,
  `Papers.arxiv_2609_11500.eigenvalueMultiplicity_bvsGraph_22`,
  `Papers.arxiv_2609_11500.eigenvalueMultiplicity_bvsGraph_4`,
  `Papers.arxiv_2609_11500.eigenvalueMultiplicity_bvsGraph_neg_5`,
  `Papers.arxiv_2609_11500.spectrumMultiset_bvsGraph`,
  `Papers.arxiv_2609_11500.hasThreeEigenvalues_bvsComplGraph`,
  `Papers.arxiv_2609_11500.spectrumMultiset_bvsComplGraph`,
  `Papers.arxiv_2609_11500.eigenvalueMultiplicity_bvsComplGraph_220`,
  `Papers.arxiv_2609_11500.eigenvalueMultiplicity_bvsComplGraph_4`,
  `Papers.arxiv_2609_11500.eigenvalueMultiplicity_bvsComplGraph_neg_5`,
  `Papers.arxiv_2609_11500.eigenvalues₀_last_bvsComplGraph`.
- **Clique and clique-cover bounds**: `Papers.arxiv_2609_11500.cliqueNum_bvsComplGraph_le`,
  `Papers.arxiv_2609_11500.indepNum_bvsGraph_le`,
  `Papers.arxiv_2609_11500.cliqueNum_bvsGraph_eq_three`,
  `Papers.arxiv_2609_11500.cliqueNum_bvsGraph_le`,
  `Papers.arxiv_2609_11500.six_le_cliqueCoverNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.five_le_cliqueCoverNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.coe_six_le_cliqueCoverNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.coe_five_le_cliqueCoverNumber_bvsComplGraph`,
  `Papers.arxiv_2609_11500.dominationNumber_lt_cliqueCoverNumber_bvsComplGraph`.

## Source correspondence

Corresponds to `counterexample.tex`, Section 3 (`lines 169–199`):
- `lines 169–173`: `bvsGraph`, `bvsComplGraph`, `bvsGraph_isSRGWith`, `bvsComplGraph_isSRGWith`,
  `not_isDominatingSet_bvsComplGraph_of_card_le_two`, `bvsComplGraph_triangle_dominates`,
  `dominationNumber_bvsComplGraph`.
- `lines 176–179`: `spectrumMultiset_bvsComplGraph`, `hasThreeEigenvalues_bvsComplGraph`,
  `eigenvalueMultiplicity_bvsComplGraph_220`, `eigenvalueMultiplicity_bvsComplGraph_4`,
  `eigenvalueMultiplicity_bvsComplGraph_neg_5`, `eigenvalues₀_last_bvsComplGraph`.
- `lines 174, 181–199`: `cliqueNum_bvsComplGraph_le`, `indepNum_bvsGraph_le`,
  `cliqueNum_bvsGraph_le`, `six_le_cliqueCoverNumber_bvsComplGraph`,
  `five_le_cliqueCoverNumber_bvsComplGraph`.

## Formalization Notes

Four minor statement discrepancies in `counterexample.tex`
(`arXiv:2609.11500v1`, Section 3, `lines 170–199`) are repaired here and documented with explicit
counterexamples in `Papers.arxiv_2609_11500.Errata` and `README.md#formalization-notes`:
1. Line 170 writes $\gamma(H) = 3$ where the discussion and proof concern $G = \overline{H}$. In
   fact $\gamma(G) = 3$ (`dominationNumber_bvsComplGraph`), whereas $H$ is $22$-regular on $243$
   vertices and therefore satisfies $11 \le \gamma(H)$ (`eleven_le_dominationNumber_bvsGraph`).
2. Lines 170–171 state that $G$ is strongly regular with parameters $(243, 198, 199, 200)$; since
   $H$ is $\mathrm{SRG}(243, 22, 1, 2)$, the complement $G = \overline{H}$ has valency
   $243 - 22 - 1 = 220$ and parameters $(243, 220, 199, 200)$ (`bvsComplGraph_isSRGWith`,
   `not_bvsComplGraph_isSRGWith_198`).
3. Lines 181–185 state $\omega(G) \le 1 - k / s$ as a bound for regular graphs in general; while
   that inequality need not hold on arbitrary connected $k$-regular graphs, it holds for strongly
   regular graphs such as $G = \mathrm{bvsComplGraph}\ i$ (`cliqueNum_bvsComplGraph_le`).
4. Lines 194–199 display $\omega(H) \le 45$ immediately after deriving $\omega(G) \le 45$ and
   deduce $\theta(G) \ge 5$; it is $\omega(G) \le 45$ on the $243$-vertex graph $G$ that yields the
   sharper bound $6 \le \theta(G)$ (`six_le_cliqueCoverNumber_bvsComplGraph`) and hence
   $5 \le \theta(G)$ (`five_le_cliqueCoverNumber_bvsComplGraph`), while $\omega(H) = 3 \le 45$
   also holds (`cliqueNum_bvsGraph_eq_three`, `cliqueNum_bvsGraph_le`).
-/

public section

namespace Papers.arxiv_2609_11500

open SimpleGraph TauCeti
open PaperLib.SimpleGraph (cliqueCoverNumber cliqueCoverNumber_ne_top_of_finite)

/-! ### 1. The Berlekamp–van Lint–Seidel Graph and Its Complement -/

section BvsGraph

/-- The Berlekamp–van Lint–Seidel graph `H` attached to coordinate puncture `i : Fin 12` of the
extended ternary Golay code: a strongly regular graph `SRG(243, 22, 1, 2)` on the `243` cosets of
`TauCeti.punctureAt TauCeti.TernaryGolay.code i`. -/
@[expose] noncomputable def bvsGraph (i : Fin 12) :
    SimpleGraph
      ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸
        punctureAt TernaryGolay.code i) :=
  SimpleGraph.berlekampVanLintSeidelGraph i

/-- Definitional expansion of `Papers.arxiv_2609_11500.bvsGraph`. -/
theorem bvsGraph_def (i : Fin 12) :
    bvsGraph i = SimpleGraph.berlekampVanLintSeidelGraph i :=
  rfl

/-- The complement `G = Hᶜ` of the Berlekamp–van Lint–Seidel graph at coordinate puncture
`i : Fin 12`, a strongly regular graph `SRG(243, 220, 199, 200)` on `243` vertices. -/
@[expose] noncomputable def bvsComplGraph (i : Fin 12) :
    SimpleGraph
      ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸
        punctureAt TernaryGolay.code i) :=
  (bvsGraph i)ᶜ

/-- Definitional expansion of `Papers.arxiv_2609_11500.bvsComplGraph`. -/
theorem bvsComplGraph_def (i : Fin 12) :
    bvsComplGraph i = (bvsGraph i)ᶜ :=
  rfl

/-- Adjacency characterization for `bvsGraph i` via coset weight `1`. -/
@[simp, grind =]
theorem bvsGraph_adj_iff (i : Fin 12)
    (D₁ D₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :
    (bvsGraph i).Adj D₁ D₂ ↔
      (punctureAt TernaryGolay.code i).cosetWeight (D₁ - D₂) = 1 := by
  rw [bvsGraph_def, SimpleGraph.berlekampVanLintSeidelGraph_adj_iff]

/-- Adjacency in `bvsGraph i` in terms of a weight-`1` difference `Pi.single j a` (`a ≠ 0`). -/
theorem bvsGraph_adj_iff_exists_single (i : Fin 12)
    (D₁ D₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :
    (bvsGraph i).Adj D₁ D₂ ↔
      ∃ (j : ({i}ᶜ : Set (Fin 12))) (a : ZMod 3),
        a ≠ 0 ∧ D₁ - D₂ = Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j a) := by
  rw [bvsGraph_def, SimpleGraph.berlekampVanLintSeidelGraph_adj_iff_exists_single]

/-- Adjacency characterization for `bvsComplGraph i` in terms of non-equality and coset weight
different from `1`. -/
@[simp, grind =]
theorem bvsComplGraph_adj_iff (i : Fin 12)
    (D₁ D₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :
    (bvsComplGraph i).Adj D₁ D₂ ↔
      D₁ ≠ D₂ ∧ (punctureAt TernaryGolay.code i).cosetWeight (D₁ - D₂) ≠ 1 := by
  rw [bvsComplGraph_def, compl_adj, bvsGraph_adj_iff]

/-- Adjacency characterization for `bvsComplGraph i` in terms of non-adjacency in `bvsGraph i`. -/
theorem bvsComplGraph_adj_iff_not_adj (i : Fin 12)
    (D₁ D₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) :
    (bvsComplGraph i).Adj D₁ D₂ ↔ D₁ ≠ D₂ ∧ ¬ (bvsGraph i).Adj D₁ D₂ := by
  rw [bvsComplGraph_def, compl_adj]

/-- The vertex set of `bvsGraph i` has cardinality `243`. -/
theorem bvsGraph_card (i : Fin 12) :
    Fintype.card
        ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) = 243 :=
  SimpleGraph.card_berlekampVanLintSeidelGraph_verts i

/-- The vertex set of `bvsComplGraph i` has cardinality `243`. -/
theorem bvsComplGraph_card (i : Fin 12) :
    Fintype.card
        ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i) = 243 :=
  SimpleGraph.card_berlekampVanLintSeidelGraph_verts i

/-- `bvsGraph i` is connected. -/
theorem bvsGraph_connected (i : Fin 12) : (bvsGraph i).Connected := by
  rw [bvsGraph_def]
  exact SimpleGraph.berlekampVanLintSeidelGraph_connected i

/-- `bvsGraph i` has diameter `2`. -/
theorem bvsGraph_diam (i : Fin 12) : (bvsGraph i).diam = 2 := by
  rw [bvsGraph_def]
  exact SimpleGraph.berlekampVanLintSeidelGraph_diam i

private lemma isSRGWith_congr_decidable {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ = G₂) [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj]
    {n k ℓ μ : ℕ} (h : G₁.IsSRGWith n k ℓ μ) : G₂.IsSRGWith n k ℓ μ := by
  subst hG
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  exact h

/-- `bvsGraph i` is strongly regular with parameters `SRG(243, 22, 1, 2)`. -/
theorem bvsGraph_isSRGWith (i : Fin 12) [DecidableRel (bvsGraph i).Adj] :
    (bvsGraph i).IsSRGWith 243 22 1 2 := by
  classical
  exact isSRGWith_congr_decidable (bvsGraph_def i).symm
    (SimpleGraph.berlekampVanLintSeidelGraph_isSRGWith i)

/-- `bvsComplGraph i` is strongly regular with parameters `SRG(243, 220, 199, 200)`. -/
theorem bvsComplGraph_isSRGWith (i : Fin 12) [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).IsSRGWith 243 220 199 200 := by
  classical
  exact isSRGWith_congr_decidable (by rw [bvsComplGraph_def, bvsGraph_def])
    (SimpleGraph.berlekampVanLintSeidelGraph_compl_isSRGWith i)

/-- `bvsComplGraph i` is connected. -/
theorem bvsComplGraph_connected (i : Fin 12) : (bvsComplGraph i).Connected := by
  classical
  exact (bvsComplGraph_isSRGWith i).connected (by decide) (by decide)

/-- `bvsComplGraph i` is `220`-regular. -/
theorem bvsComplGraph_isRegular (i : Fin 12) [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).IsRegularOfDegree 220 :=
  (bvsComplGraph_isSRGWith i).regular

/-- Correction to the source paper's `(243, 198, 199, 200)` parameter typo: `bvsComplGraph i` is
`220`-regular and therefore not `IsSRGWith 243 198 199 200`. -/
theorem not_bvsComplGraph_isSRGWith_198 (i : Fin 12) [DecidableRel (bvsComplGraph i).Adj] :
    ¬ (bvsComplGraph i).IsSRGWith 243 198 199 200 := by
  intro h
  have h198 := h.regular 0
  have h220 := (bvsComplGraph_isSRGWith i).regular 0
  omega

end BvsGraph

/-! ### 2. Domination Number `γ(G) = 3` -/

section Domination

private lemma exists_commonNeighbor_of_ne_bvsGraph (i : Fin 12)
    {u v : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i}
    (huv : u ≠ v) :
    ∃ w, w ∈ (bvsGraph i).commonNeighbors u v := by
  classical
  have hsrg := bvsGraph_isSRGWith i
  have hpos : 0 < Fintype.card ((bvsGraph i).commonNeighbors u v) := by
    by_cases hadj : (bvsGraph i).Adj u v
    · rw [hsrg.of_adj u v hadj]; omega
    · rw [hsrg.of_not_adj huv hadj]; omega
  obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨w, hw⟩

/-- No vertex subset `S` of cardinality at most `2` dominates `bvsComplGraph i`: if `S = {u, v}`
with `u ≠ v`, then `bvsGraph i` gives a common neighbor `w` of `u` and `v` (`μ = 2`, `ℓ = 1`),
which lies outside `S` and is adjacent to neither `u` nor `v` in `bvsComplGraph i`. -/
theorem not_isDominatingSet_bvsComplGraph_of_card_le_two (i : Fin 12)
    {S : Finset ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)}
    (hcard : S.card ≤ 2) :
    ¬ (bvsComplGraph i).IsDominatingSet (S : Set _) := by
  classical
  intro hdom
  rcases Nat.le_iff_lt_or_eq.mp hcard with hlt | h2
  · rcases Nat.lt_succ_iff.mp hlt with hlt1
    rcases Nat.le_iff_lt_or_eq.mp hlt1 with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      obtain ⟨v, hv, _⟩ := hdom 0 (by simp)
      simp at hv
    · obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp h1
      subst hSu
      have hdeg : ((bvsGraph i).neighborFinset u).card = 22 := by
        rw [card_neighborFinset_eq_degree]
        exact (bvsGraph_isSRGWith i).regular u
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < ((bvsGraph i).neighborFinset u).card by omega)
      rw [mem_neighborFinset] at hw
      have hne : w ≠ u := hw.symm.ne
      obtain ⟨x, hx, hadj⟩ := hdom w (by simpa using hne)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      rw [bvsComplGraph_adj_iff_not_adj] at hadj
      exact hadj.2 hw.symm
  · obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp h2
    subst hSuv
    obtain ⟨w, hw⟩ := exists_commonNeighbor_of_ne_bvsGraph i huv
    rw [mem_commonNeighbors] at hw
    have hwu : w ≠ u := hw.1.symm.ne
    have hwv : w ≠ v := hw.2.symm.ne
    have hw_notMem : w ∉ (({u, v} : Finset _) : Set _) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨hwu, hwv⟩
    obtain ⟨x, hx, hadj⟩ := hdom w hw_notMem
    rw [bvsComplGraph_adj_iff_not_adj] at hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hadj.2 hw.1.symm
    · exact hadj.2 hw.2.symm

private lemma single_one_adj_single_two_bvsGraph (i : Fin 12) (j : ({i}ᶜ : Set (Fin 12))) :
    let s₁ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i :=
      Submodule.Quotient.mk (Pi.single j (1 : ZMod 3))
    let s₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i :=
      Submodule.Quotient.mk (Pi.single j (2 : ZMod 3))
    (bvsGraph i).Adj 0 s₁ ∧ (bvsGraph i).Adj 0 s₂ ∧ (bvsGraph i).Adj s₁ s₂ := by
  intro s₁ s₂
  have hneg1 : -(1 : ZMod 3) = 2 := by decide
  have hneg2 : -(2 : ZMod 3) = 1 := by decide
  have h1sub2 : (1 : ZMod 3) - 2 = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [bvsGraph_adj_iff_exists_single]
    refine ⟨j, 2, by decide, ?_⟩
    change (0 : _ ⧸ _) - Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 1) =
      Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 2)
    rw [zero_sub, ← Submodule.Quotient.mk_neg, ← Pi.single_neg, hneg1]
  · rw [bvsGraph_adj_iff_exists_single]
    refine ⟨j, 1, by decide, ?_⟩
    change (0 : _ ⧸ _) - Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 2) =
      Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 1)
    rw [zero_sub, ← Submodule.Quotient.mk_neg, ← Pi.single_neg, hneg2]
  · rw [bvsGraph_adj_iff_exists_single]
    refine ⟨j, 2, by decide, ?_⟩
    change Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 1) -
        Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 2) =
      Submodule.Quotient.mk (Pi.single (M := fun _ ↦ ZMod 3) j 2)
    rw [← Submodule.Quotient.mk_sub]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp [h1sub2]
    · simp [hk]

/-- Every coordinate `j : ({i}ᶜ : Set (Fin 12))` yields an explicit triangle `{0, s₁, s₂}` in
`bvsGraph i` that dominates `bvsComplGraph i` and has cardinality `3` (since `ℓ(bvsGraph i) = 1`,
no vertex outside `{0, s₁, s₂}` can be adjacent in `bvsGraph i` to both `0` and `s₁`). -/
theorem bvsComplGraph_triangle_dominates (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    (j : ({i}ᶜ : Set (Fin 12))) :
    let s₁ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i :=
      Submodule.Quotient.mk (Pi.single j (1 : ZMod 3))
    let s₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i :=
      Submodule.Quotient.mk (Pi.single j (2 : ZMod 3))
    ({0, s₁, s₂} : Finset _).card = 3 ∧
      (bvsComplGraph i).IsDominatingSet (({0, s₁, s₂} : Finset _) : Set _) := by
  classical
  intro s₁ s₂
  obtain ⟨h01, h02, h12⟩ := single_one_adj_single_two_bvsGraph i j
  have hne01 : (0 : _ ⧸ _) ≠ s₁ := h01.ne
  have hne02 : (0 : _ ⧸ _) ≠ s₂ := h02.ne
  have hne12 : s₁ ≠ s₂ := h12.ne
  have hcard : ({0, s₁, s₂} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  refine ⟨hcard, fun w hw ↦ ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hw
  obtain ⟨hw0, hw1, hw2⟩ := hw
  by_contra hno
  push Not at hno
  have hw_adj0 : (bvsGraph i).Adj 0 w := by
    have h0 := hno 0 (by simp)
    rw [bvsComplGraph_adj_iff_not_adj, not_and, not_not] at h0
    exact (h0 hw0).symm
  have hw_adj1 : (bvsGraph i).Adj s₁ w := by
    have h1 := hno s₁ (by simp)
    rw [bvsComplGraph_adj_iff_not_adj, not_and, not_not] at h1
    exact (h1 hw1).symm
  have hs2_mem : s₂ ∈ (bvsGraph i).commonNeighbors 0 s₁ :=
    (mem_commonNeighbors (bvsGraph i)).mpr ⟨h02, h12⟩
  have hw_mem : w ∈ (bvsGraph i).commonNeighbors 0 s₁ :=
    (mem_commonNeighbors (bvsGraph i)).mpr ⟨hw_adj0, hw_adj1⟩
  have hgt : 1 < Fintype.card ((bvsGraph i).commonNeighbors 0 s₁) :=
    Fintype.one_lt_card_iff.mpr
      ⟨⟨s₂, hs2_mem⟩, ⟨w, hw_mem⟩, fun h ↦ hw2 (congrArg Subtype.val h).symm⟩
  have heq : Fintype.card ((bvsGraph i).commonNeighbors 0 s₁) = 1 :=
    (bvsGraph_isSRGWith i).of_adj 0 s₁ h01
  omega

/-- Exact domination number of the complement of the Berlekamp–van Lint–Seidel graph:
`γ(bvsComplGraph i) = 3`. -/
theorem dominationNumber_bvsComplGraph (i : Fin 12) :
    (bvsComplGraph i).dominationNumber = 3 := by
  classical
  have hge : 3 ≤ (bvsComplGraph i).dominationNumber := by
    obtain ⟨S, hS, hcard⟩ := (bvsComplGraph i).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    by_contra! hlt
    exact not_isDominatingSet_bvsComplGraph_of_card_le_two i (by omega) hS
  have hle : (bvsComplGraph i).dominationNumber ≤ 3 := by
    have hpos : 0 < Fintype.card ({i}ᶜ : Set (Fin 12)) := by
      rw [Fintype.card_compl_set]; simp
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨hcard, hdom⟩ := bvsComplGraph_triangle_dominates i j
    exact ((bvsComplGraph i).dominationNumber_le_of_isDominatingSet hdom).trans_eq hcard
  exact le_antisymm hle hge

/-- Lower bound on the domination number of the Berlekamp–van Lint–Seidel graph itself: since
`bvsGraph i` is `22`-regular on `243` vertices, every closed neighborhood has size `23`, so any
dominating set has size at least `11`. -/
theorem eleven_le_dominationNumber_bvsGraph (i : Fin 12) :
    11 ≤ (bvsGraph i).dominationNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := (bvsGraph i).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  have hcov : S.biUnion (bvsGraph i).closedNeighborFinset = Finset.univ := by
    rw [← (bvsGraph i).finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
      ← (bvsGraph i).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ]
    exact hS
  have hle_sum : 243 ≤ ∑ v ∈ S, ((bvsGraph i).closedNeighborFinset v).card := by
    have h := Finset.card_biUnion_le (s := S) (t := (bvsGraph i).closedNeighborFinset)
    rw [hcov, Finset.card_univ, bvsGraph_card i] at h
    exact h
  have hbound : ∀ v ∈ S, ((bvsGraph i).closedNeighborFinset v).card ≤ 23 := fun v _ ↦ by
    rw [(bvsGraph i).closedNeighborFinset_def v]
    have hcard_n : ((bvsGraph i).neighborFinset v).card = 22 := by
      rw [card_neighborFinset_eq_degree]
      exact (bvsGraph_isSRGWith i).regular v
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hmul : ∑ v ∈ S, ((bvsGraph i).closedNeighborFinset v).card ≤ S.card * 23 := by
    calc ∑ v ∈ S, ((bvsGraph i).closedNeighborFinset v).card
        ≤ ∑ _v ∈ S, 23 := Finset.sum_le_sum hbound
      _ = S.card * 23 := by simp
  omega

end Domination

/-! ### 3. Exact Adjacency Spectrum of `H` and `G` -/

section Spectrum

/-- The SRG discriminant for parameters `(243, 22, 1, 2)` equals `81`. -/
theorem srgDiscriminant_22_1_2 : srgDiscriminant 22 1 2 = 81 := by
  rw [srgDiscriminant_def]
  norm_num

/-- The larger non-principal eigenvalue of `SRG(243, 22, 1, 2)` equals `4`. -/
theorem srgEigPos_22_1_2 : srgEigPos 22 1 2 = 4 := by
  rw [srgEigPos_def, srgDiscriminant_22_1_2, show (81 : ℝ) = 9 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The smaller non-principal eigenvalue of `SRG(243, 22, 1, 2)` equals `-5`. -/
theorem srgEigNeg_22_1_2 : srgEigNeg 22 1 2 = -5 := by
  rw [srgEigNeg_def, srgDiscriminant_22_1_2, show (81 : ℝ) = 9 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The larger non-principal eigenvalue of the complement `SRG(243, 220, 199, 200)` equals `4`. -/
theorem srgEigPos_220_199_200 : srgEigPos 220 199 200 = 4 := by
  have h81 : srgDiscriminant 220 199 200 = 81 := by rw [srgDiscriminant_def]; norm_num
  rw [srgEigPos_def, h81, show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The smaller non-principal eigenvalue of the complement `SRG(243, 220, 199, 200)` equals `-5`. -/
theorem srgEigNeg_220_199_200 : srgEigNeg 220 199 200 = -5 := by
  have h81 : srgDiscriminant 220 199 200 = 81 := by rw [srgDiscriminant_def]; norm_num
  rw [srgEigNeg_def, h81, show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- `bvsGraph i` is a connected graph with three distinct eigenvalues `22 > 4 > -5`. -/
theorem hasThreeEigenvalues_bvsGraph (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsGraph i).Adj] :
    (bvsGraph i).HasThreeEigenvalues 22 4 (-5) := by
  have h := (bvsGraph_isSRGWith i).hasThreeEigenvalues (by decide) (by decide)
  rwa [srgEigPos_22_1_2, srgEigNeg_22_1_2] at h

/-- The principal eigenvalue `22` of `bvsGraph i` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_bvsGraph_22 (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsGraph i).Adj] :
    (bvsGraph i).eigenvalueMultiplicity 22 = 1 :=
  (bvsGraph_isSRGWith i).eigenvalueMultiplicity_k (by decide) (by decide)

/-- The eigenvalue `4` of `bvsGraph i` has multiplicity `132`. -/
theorem eigenvalueMultiplicity_bvsGraph_4 (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsGraph i).Adj] :
    (bvsGraph i).eigenvalueMultiplicity 4 = 132 := by
  have h := (bvsGraph_isSRGWith i).eigenvalueMultiplicity_srgEigPos_eq_div (by decide) (by decide)
  rw [srgEigPos_22_1_2, srgEigNeg_22_1_2] at h
  have hR : ((bvsGraph i).eigenvalueMultiplicity 4 : ℝ) = 132 := by linarith
  exact_mod_cast hR

/-- The eigenvalue `-5` of `bvsGraph i` has multiplicity `110`. -/
theorem eigenvalueMultiplicity_bvsGraph_neg_5 (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsGraph i).Adj] :
    (bvsGraph i).eigenvalueMultiplicity (-5) = 110 := by
  have h := (bvsGraph_isSRGWith i).eigenvalueMultiplicity_srgEigNeg_eq_div (by decide) (by decide)
  rw [srgEigPos_22_1_2, srgEigNeg_22_1_2] at h
  have hR : ((bvsGraph i).eigenvalueMultiplicity (-5) : ℝ) = 110 := by linarith
  exact_mod_cast hR

/-- Exact real adjacency spectrum of `bvsGraph i`: `{22^(1), 4^(132), (-5)^(110)}`. -/
theorem spectrumMultiset_bvsGraph (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsGraph i).Adj] :
    (bvsGraph i).spectrumMultiset =
      Multiset.replicate 1 (22 : ℝ) + Multiset.replicate 132 4 +
        Multiset.replicate 110 (-5) := by
  have h := (bvsGraph_isSRGWith i).spectrumMultiset_eq (by decide) (by decide)
  rwa [srgEigPos_22_1_2, srgEigNeg_22_1_2, eigenvalueMultiplicity_bvsGraph_4,
    eigenvalueMultiplicity_bvsGraph_neg_5] at h

/-- `bvsComplGraph i` is a connected graph with three distinct eigenvalues `220 > 4 > -5`. -/
theorem hasThreeEigenvalues_bvsComplGraph (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).HasThreeEigenvalues 220 4 (-5) := by
  have h := (bvsComplGraph_isSRGWith i).hasThreeEigenvalues (by decide) (by decide)
  rwa [srgEigPos_220_199_200, srgEigNeg_220_199_200] at h

private lemma spectrumMultiset_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂)
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj] :
    G₁.spectrumMultiset = G₂.spectrumMultiset := by
  subst hG
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- Exact real adjacency spectrum of `bvsComplGraph i`:
`\mathrm{Spec}(G) = {220^(1), 4^(110), (-5)^(132)}`. -/
theorem spectrumMultiset_bvsComplGraph (i : Fin 12)
    [instD : DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [instRc : DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).spectrumMultiset =
      Multiset.replicate 1 (220 : ℝ) + Multiset.replicate 110 4 +
        Multiset.replicate 132 (-5) := by
  let instR : DecidableRel (bvsGraph i).Adj := Classical.decRel _
  have hspec :=
    @IsSRGWith.compl_spectrumMultiset_eq _ _ (bvsGraph i) instR 243 22 1 2
      instD (@bvsGraph_isSRGWith i instR) (by decide) (by decide)
  have h220 : ((243 : ℕ) : ℝ) - 1 - ((22 : ℕ) : ℝ) = 220 := by norm_num
  have h4 : (-1 : ℝ) - (-5 : ℝ) = 4 := by norm_num
  have hn5 : (-1 : ℝ) - (4 : ℝ) = -5 := by norm_num
  rw [srgEigPos_22_1_2, srgEigNeg_22_1_2, @eigenvalueMultiplicity_bvsGraph_4 i instD instR,
    @eigenvalueMultiplicity_bvsGraph_neg_5 i instD instR, h220, h4, hn5] at hspec
  exact (spectrumMultiset_congr_decidable (bvsComplGraph_def i)
    (inst₁ := instRc)).trans hspec

/-- The principal eigenvalue `220` of `bvsComplGraph i` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_bvsComplGraph_220 (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).eigenvalueMultiplicity 220 = 1 := by
  rw [← count_spectrumMultiset_eq_eigenvalueMultiplicity, spectrumMultiset_bvsComplGraph]
  simp only [Multiset.count_add, Multiset.count_replicate]
  norm_num

/-- The eigenvalue `4` of `bvsComplGraph i` has multiplicity `110`. -/
theorem eigenvalueMultiplicity_bvsComplGraph_4 (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).eigenvalueMultiplicity 4 = 110 := by
  rw [← count_spectrumMultiset_eq_eigenvalueMultiplicity, spectrumMultiset_bvsComplGraph]
  simp only [Multiset.count_add, Multiset.count_replicate]
  norm_num

/-- The eigenvalue `-5` of `bvsComplGraph i` has multiplicity `132`. -/
theorem eigenvalueMultiplicity_bvsComplGraph_neg_5 (i : Fin 12)
    [DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).eigenvalueMultiplicity (-5) = 132 := by
  rw [← count_spectrumMultiset_eq_eigenvalueMultiplicity, spectrumMultiset_bvsComplGraph]
  simp only [Multiset.count_add, Multiset.count_replicate]
  norm_num

private lemma eigenvalues₀_last_congr_decidable {V : Type*} [Fintype V]
    [DecidableEq V] {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂)
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj]
    (hlt₁ hlt₂ : Fintype.card V - 1 < Fintype.card V) :
    (G₁.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, hlt₁⟩ =
      (G₂.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, hlt₂⟩ := by
  subst hG
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- The least adjacency eigenvalue of `bvsComplGraph i` equals `-5`. -/
theorem eigenvalues₀_last_bvsComplGraph (i : Fin 12)
    [instD : DecidableEq ((({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i)]
    [instRc : DecidableRel (bvsComplGraph i).Adj] :
    ((bvsComplGraph i).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -5 := by
  let instR : DecidableRel (bvsGraph i).Adj := Classical.decRel _
  have hlast :=
    (@IsSRGWith.eigenvalues₀_last_compl_eq _ _ (bvsGraph i) instR 243 22 1 2
      instD (@bvsGraph_isSRGWith i instR) (by decide) (by decide)).1
  have hn5 : (-1 : ℝ) - (4 : ℝ) = -5 := by norm_num
  rw [srgEigPos_22_1_2, hn5] at hlast
  have heq := eigenvalues₀_last_congr_decidable (bvsComplGraph_def i) (inst₁ := instRc)
    (Nat.sub_lt Fintype.card_pos one_pos)
    (Nat.sub_lt (by rw [bvsGraph_card i]; omega) one_pos)
  exact heq.trans hlast

end Spectrum

/-! ### 4. Delsarte–Hoffman Clique Bound `ω(G) ≤ 45` and Clique-Cover Bound `6 ≤ θ(G)` -/

section CliqueAndCliqueCover

/-- **Delsarte–Hoffman clique bound**: `(bvsComplGraph i).cliqueNum ≤ 45`, since `bvsComplGraph i`
is `SRG(243, 220, 199, 200)` with least eigenvalue `-5` and `1 - 220 / (-5) = 45`. -/
theorem cliqueNum_bvsComplGraph_le (i : Fin 12) :
    (bvsComplGraph i).cliqueNum ≤ 45 := by
  classical
  have h := (bvsComplGraph_isSRGWith i).cliqueNum_le_one_sub_div (by decide) (by decide)
  rw [srgEigNeg_220_199_200] at h
  have hR : ((bvsComplGraph i).cliqueNum : ℝ) ≤ 45 := by linarith
  exact_mod_cast hR

/-- Dual Delsarte–Hoffman independence bound on `bvsGraph i`: `(bvsGraph i).indepNum ≤ 45`. -/
theorem indepNum_bvsGraph_le (i : Fin 12) :
    (bvsGraph i).indepNum ≤ 45 := by
  simpa [bvsComplGraph_def, cliqueNum_compl] using cliqueNum_bvsComplGraph_le i

/-- The Berlekamp–van Lint–Seidel graph `bvsGraph i` has exact clique number `3` (witnessed by a
coordinate triangle `{0, s₁, s₂}`, while `ℓ = 1` forbids `4`-cliques). -/
theorem cliqueNum_bvsGraph_eq_three (i : Fin 12) :
    (bvsGraph i).cliqueNum = 3 := by
  classical
  have hge : 3 ≤ (bvsGraph i).cliqueNum := by
    have hpos : 0 < Fintype.card ({i}ᶜ : Set (Fin 12)) := by
      rw [Fintype.card_compl_set]; simp
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨h01, h02, h12⟩ := single_one_adj_single_two_bvsGraph i j
    let s₁ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i :=
      Submodule.Quotient.mk (Pi.single j (1 : ZMod 3))
    let s₂ : (({i}ᶜ : Set (Fin 12)) → ZMod 3) ⧸ punctureAt TernaryGolay.code i :=
      Submodule.Quotient.mk (Pi.single j (2 : ZMod 3))
    have hclq : (bvsGraph i).IsClique (({0, s₁, s₂} : Finset _) : Set _) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact h01
      · exact h02
      · exact h01.symm
      · exact absurd rfl hne
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact absurd rfl hne
    have hnot : (0 : _ ⧸ _) ∉ ({s₁, s₂} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01.ne, h02.ne⟩
    have hcard : ({0, s₁, s₂} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h12.ne]
    exact hcard.symm.le.trans hclq.card_le_cliqueNum
  have hle : (bvsGraph i).cliqueNum ≤ 3 := by
    obtain ⟨S, hS⟩ := (bvsGraph i).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_contra! hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hcard_sdiff : 2 ≤ (S \ {u, v}).card := by
      have hsub : S ∩ {u, v} = {u, v} := Finset.inter_eq_right.mpr fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_sdiff_add_card_inter S {u, v}
      rw [hsub, Finset.card_pair huv] at h2
      omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ {u, v}).card)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁ hw₂
    have hm1 : w₁ ∈ (bvsGraph i).commonNeighbors u v :=
      (mem_commonNeighbors (bvsGraph i)).mpr
        ⟨hS.isClique hu hw₁.1 (Ne.symm hw₁.2.1), hS.isClique hv hw₁.1 (Ne.symm hw₁.2.2)⟩
    have hm2 : w₂ ∈ (bvsGraph i).commonNeighbors u v :=
      (mem_commonNeighbors (bvsGraph i)).mpr
        ⟨hS.isClique hu hw₂.1 (Ne.symm hw₂.2.1), hS.isClique hv hw₂.1 (Ne.symm hw₂.2.2)⟩
    have hlt1 : 1 < Fintype.card ((bvsGraph i).commonNeighbors u v) :=
      Fintype.one_lt_card_iff.mpr
        ⟨⟨w₁, hm1⟩, ⟨w₂, hm2⟩, fun h ↦ hw12 (congrArg Subtype.val h)⟩
    have heq1 : Fintype.card ((bvsGraph i).commonNeighbors u v) = 1 :=
      (bvsGraph_isSRGWith i).of_adj u v (hS.isClique hu hv huv)
    omega
  exact le_antisymm hle hge

/-- Clique-number bound `(bvsGraph i).cliqueNum ≤ 45` (matching the literal inequality written in
the source paper; in fact `(bvsGraph i).cliqueNum = 3`). -/
theorem cliqueNum_bvsGraph_le (i : Fin 12) :
    (bvsGraph i).cliqueNum ≤ 45 := by
  have h3 := cliqueNum_bvsGraph_eq_three i
  omega

/-- Clique-cover lower bound `6 ≤ θ(bvsComplGraph i)` (`ℕ` form), deduced from `|V| = 243 ≤
ω(G) * θ(G) ≤ 45 * θ(G)`. -/
theorem six_le_cliqueCoverNumber_bvsComplGraph (i : Fin 12) :
    6 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat := by
  have hmul := (bvsComplGraph i).card_le_cliqueNum_mul_cliqueCoverNumber
  rw [bvsComplGraph_card i] at hmul
  have hω := cliqueNum_bvsComplGraph_le i
  have h45 : 243 ≤ 45 * (cliqueCoverNumber (bvsComplGraph i)).toNat :=
    hmul.trans (Nat.mul_le_mul_right _ hω)
  omega

/-- Weakened clique-cover lower bound `5 ≤ θ(bvsComplGraph i)` (`ℕ` form) matching the statement in
the source paper. -/
theorem five_le_cliqueCoverNumber_bvsComplGraph (i : Fin 12) :
    5 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat :=
  (by decide : 5 ≤ 6).trans (six_le_cliqueCoverNumber_bvsComplGraph i)

/-- Extended-natural clique-cover lower bound `(6 : ℕ∞) ≤ cliqueCoverNumber (bvsComplGraph i)`. -/
theorem coe_six_le_cliqueCoverNumber_bvsComplGraph (i : Fin 12) :
    (6 : ℕ∞) ≤ cliqueCoverNumber (bvsComplGraph i) := by
  calc
    (6 : ℕ∞) ≤ ((cliqueCoverNumber (bvsComplGraph i)).toNat : ℕ∞) :=
      Nat.cast_le.mpr (six_le_cliqueCoverNumber_bvsComplGraph i)
    _ = cliqueCoverNumber (bvsComplGraph i) :=
      ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite (bvsComplGraph i))

/-- Extended-natural clique-cover lower bound `(5 : ℕ∞) ≤ cliqueCoverNumber (bvsComplGraph i)`. -/
theorem coe_five_le_cliqueCoverNumber_bvsComplGraph (i : Fin 12) :
    (5 : ℕ∞) ≤ cliqueCoverNumber (bvsComplGraph i) :=
  (by decide : (5 : ℕ∞) ≤ 6).trans (coe_six_le_cliqueCoverNumber_bvsComplGraph i)

/-- Strict separation `γ(G) < θ(G)` for the complement of the Berlekamp–van Lint–Seidel graph:
`3 = γ(bvsComplGraph i) < 6 ≤ θ(bvsComplGraph i)`. -/
theorem dominationNumber_lt_cliqueCoverNumber_bvsComplGraph (i : Fin 12) :
    (bvsComplGraph i).dominationNumber < (cliqueCoverNumber (bvsComplGraph i)).toNat := by
  rw [dominationNumber_bvsComplGraph i]
  have h6 := six_le_cliqueCoverNumber_bvsComplGraph i
  omega

end CliqueAndCliqueCover

end Papers.arxiv_2609_11500
