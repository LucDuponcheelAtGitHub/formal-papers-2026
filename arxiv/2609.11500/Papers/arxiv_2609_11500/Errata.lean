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

public import Papers.arxiv_2609_11500.SpectrumAndClique

/-!
# Statement Discrepancies and Repaired Bounds for `arXiv:2609.11500v1`

Formalizes counterexamples on genuine `SimpleGraph` carriers and sharp repaired theorems for the
four statement discrepancies in Section 3 (`lines 169–199`) of Tom Adamczewski and William F.
Klostermeyer, *"A Counterexample to an Eternal Domination Conjecture"* (`arXiv:2609.11500v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Domination number of $H$ vs. $G = \overline{H}$ (`line 170`)**:
   The text writes $\gamma(H) = 3$, whereas $H = \mathrm{bvsGraph}\ i$ is $22$-regular on $243$
   vertices and satisfies $11 \le \gamma(H)$ (`errata_bvsGraph_dominationNumber_bounds`), hence
   $\gamma(H) \ne 3$ (`errata_bvsGraph_dominationNumber_ne_three`). The intended identity holds on
   the complement $G = \mathrm{bvsComplGraph}\ i$: $\gamma(G) = 3$
   (`errata_bvsComplGraph_dominationNumber_repaired`).
2. **Complement strongly regular parameters (`lines 170–171`)**:
   The text states that $G = \overline{H}$ is strongly regular with parameters
   $(243, 198, 199, 200)$. No finite simple graph can realize $\mathrm{SRG}(243, 198, 199, 200)$
   because $k = 198 < 199 = \ell$ violates $k (k - \ell - 1) = (n - k - 1) \mu$
   (`errata_not_isSRGWith_243_198_199_200`), and in particular $G = \mathrm{bvsComplGraph}\ i$ is
   not $\mathrm{SRG}(243, 198, 199, 200)$ (`errata_bvsComplGraph_not_srg_198`). Since $H$ is
   $\mathrm{SRG}(243, 22, 1, 2)$, the complement $G$ has valency $243 - 22 - 1 = 220$ and is
   $\mathrm{SRG}(243, 220, 199, 200)$ (`errata_bvsComplGraph_srg_repaired`).
3. **Delsarte–Hoffman clique bound vs. Hoffman chromatic bound (`lines 181–185`)**:
   The text states $\omega(G) \le 1 - k / s$ as a bound for the clique number of a $k$-regular
   graph with least eigenvalue $s$. On general connected $k$-regular simple graphs this inequality
   need not hold: the triangular prism $(\mathrm{cycleGraph}\ 6)^c$ is connected and $3$-regular on
   $6$ vertices with least eigenvalue $s = -2$ and $\omega((\mathrm{cycleGraph}\ 6)^c) = 3 > 5 / 2
   = 1 - 3 / (-2)$ (`errata_regular_delsarte_clique_disproof`,
   `errata_not_forall_regular_cliqueNum_le_delsarte`). Two sharp repairs hold:
   - For strongly regular graphs $\mathrm{SRG}(n, k, \ell, \mu)$ with $0 < \mu$ and $k + 1 < n$
     (which covers $G = \mathrm{bvsComplGraph}\ i$), Delsarte's clique bound
     $\omega(G) \le 1 - k / s$ holds (`errata_srg_delsarte_clique_repaired`,
     `errata_srg_least_eigenvalue_clique_repaired`).
   - For arbitrary nonempty finite $k$-regular simple graphs with $1 \le k$, Hoffman's ratio bound
     instead yields the chromatic lower bound $1 - k / s \le \chi(G)$
     (`errata_regular_hoffman_chromatic_repaired`).
4. **Clique bound on $H$ vs. $G$ in the clique-covering deduction (`lines 194–199`)**:
   After deriving $\omega(G) \le 45$, line 196 writes $\omega(H) \le 45$ and concludes that this
   implies $\theta(G) \ge 5$. Because $\theta(\overline{H}) = \chi(H)$, an upper bound on
   $\omega(H)$ does not force $\theta(\overline{H}) \ge 5$, even for connected regular
   $243$-vertex graphs with connected regular complements: the $243$-cycle `cycleGraph 243` is
   connected and $2$-regular with connected $240$-regular complement and $\omega(C_{243}) = 2 \le
   45$, yet $\theta(\overline{C_{243}}) = \chi(C_{243}) = 3 < 5$
   (`errata_clique_compl_theta_disproof`,
   `errata_exists_graph_243_clique_le_45_compl_theta_lt_five`).
   Replacing $\omega(H) \le 45$ by the proved bound $\omega(G) \le 45$ on a $243$-vertex graph $G$
   yields $6 \le \theta(G)$ and hence $5 \le \theta(G)$
   (`errata_card_243_clique_implies_theta_repaired`,
   `errata_bvsComplGraph_clique_implies_theta_repaired`,
   `errata_bvsComplGraph_clique_implies_five_le_theta_repaired`,
   `errata_bvsComplGraph_theta_repaired`).

## Main declarations

- **Discrepancy 1 (`line 170`)**:
  `Papers.arxiv_2609_11500.errata_bvsGraph_dominationNumber_ne_three`,
  `Papers.arxiv_2609_11500.errata_bvsGraph_dominationNumber_bounds`,
  `Papers.arxiv_2609_11500.errata_bvsComplGraph_dominationNumber_repaired`.
- **Discrepancy 2 (`lines 170–171`)**:
  `Papers.arxiv_2609_11500.errata_not_isSRGWith_243_198_199_200`,
  `Papers.arxiv_2609_11500.errata_bvsComplGraph_not_srg_198`,
  `Papers.arxiv_2609_11500.errata_bvsComplGraph_srg_repaired`.
- **Discrepancy 3 (`lines 181–185`)**:
  `Papers.arxiv_2609_11500.errata_regular_delsarte_clique_disproof`,
  `Papers.arxiv_2609_11500.errata_not_forall_regular_cliqueNum_le_delsarte`,
  `Papers.arxiv_2609_11500.errata_srg_delsarte_clique_repaired`,
  `Papers.arxiv_2609_11500.errata_srg_least_eigenvalue_clique_repaired`,
  `Papers.arxiv_2609_11500.errata_regular_hoffman_chromatic_repaired`.
- **Discrepancy 4 (`lines 194–199`)**:
  `Papers.arxiv_2609_11500.errata_clique_compl_theta_disproof`,
  `Papers.arxiv_2609_11500.errata_exists_graph_243_clique_le_45_compl_theta_lt_five`,
  `Papers.arxiv_2609_11500.errata_card_243_clique_implies_theta_repaired`,
  `Papers.arxiv_2609_11500.errata_bvsComplGraph_clique_implies_theta_repaired`,
  `Papers.arxiv_2609_11500.errata_bvsComplGraph_clique_implies_five_le_theta_repaired`,
  `Papers.arxiv_2609_11500.errata_bvsComplGraph_theta_repaired`.

## Source correspondence

Corresponds to `counterexample.tex` (`arXiv:2609.11500v1`, Section 3,
`lines 169–199`):
- `line 170` ($\gamma(H) = 3$ vs. $\gamma(G) = 3$):
  `errata_bvsGraph_dominationNumber_ne_three`, `errata_bvsGraph_dominationNumber_bounds`,
  `errata_bvsComplGraph_dominationNumber_repaired`.
- `lines 170–171` ($\mathrm{SRG}(243, 198, 199, 200)$ vs. $\mathrm{SRG}(243, 220, 199, 200)$):
  `errata_not_isSRGWith_243_198_199_200`, `errata_bvsComplGraph_not_srg_198`,
  `errata_bvsComplGraph_srg_repaired`.
- `lines 181–185` ($\omega(G) \le 1 - k / s$ on regular vs. strongly regular graphs and
  $1 - k / s \le \chi(G)$):
  `errata_regular_delsarte_clique_disproof`, `errata_not_forall_regular_cliqueNum_le_delsarte`,
  `errata_srg_delsarte_clique_repaired`, `errata_srg_least_eigenvalue_clique_repaired`,
  `errata_regular_hoffman_chromatic_repaired`.
- `lines 194–199` ($\omega(H) \le 45 \Rightarrow \theta(G) \ge 5$ vs.
  $\omega(G) \le 45 \Rightarrow \theta(G) \ge 6 \ge 5$):
  `errata_clique_compl_theta_disproof`,
  `errata_exists_graph_243_clique_le_45_compl_theta_lt_five`,
  `errata_card_243_clique_implies_theta_repaired`,
  `errata_bvsComplGraph_clique_implies_theta_repaired`,
  `errata_bvsComplGraph_clique_implies_five_le_theta_repaired`,
  `errata_bvsComplGraph_theta_repaired`.

## Formalization Notes

Documents and repairs the four Section 3 statement discrepancies of `arXiv:2609.11500v1` listed
above; none affect the paper's main counterexample theorem $\gamma(G) = \gamma^\infty(G) = 3 < 6
\le \theta(G)$ on $G = \mathrm{bvsComplGraph}\ i$.
-/

public section

namespace Papers.arxiv_2609_11500

open SimpleGraph
open PaperLib.SimpleGraph (cliqueCoverNumber cliqueCoverNumber_def)

/-! ### 1. Discrepancy 1 (`line 170`): $\gamma(H) \ne 3$ and Repaired $\gamma(G) = 3$ -/

section DominationDiscrepancy

/-- The Berlekamp–van Lint–Seidel graph `bvsGraph i` (`SRG(243, 22, 1, 2)`) does not have
domination number `3`: every closed neighborhood has size `23`, forcing `11 ≤ γ(bvsGraph i)`. -/
theorem errata_bvsGraph_dominationNumber_ne_three (i : Fin 12) :
    (bvsGraph i).dominationNumber ≠ 3 := by
  have h11 := eleven_le_dominationNumber_bvsGraph i
  omega

/-- Combined lower bound and non-equality for the domination number of `bvsGraph i`:
`11 ≤ (bvsGraph i).dominationNumber` and `(bvsGraph i).dominationNumber ≠ 3`. -/
theorem errata_bvsGraph_dominationNumber_bounds (i : Fin 12) :
    11 ≤ (bvsGraph i).dominationNumber ∧ (bvsGraph i).dominationNumber ≠ 3 :=
  ⟨eleven_le_dominationNumber_bvsGraph i, errata_bvsGraph_dominationNumber_ne_three i⟩

/-- Repaired domination identity on the complement graph `G = bvsComplGraph i`:
`(bvsComplGraph i).dominationNumber = 3`. -/
theorem errata_bvsComplGraph_dominationNumber_repaired (i : Fin 12) :
    (bvsComplGraph i).dominationNumber = 3 :=
  dominationNumber_bvsComplGraph i

end DominationDiscrepancy

/-! ### 2. Discrepancy 2 (`lines 170–171`): Strongly Regular Parameters of $G = \overline{H}$ -/

section SrgParameterDiscrepancy

/-- No finite simple graph can be strongly regular with parameters `(243, 198, 199, 200)`, since
`198 * (198 - 199 - 1) = 0 ≠ 8800 = (243 - 198 - 1) * 200` violates the strongly regular parameter
identity `k * (k - ℓ - 1) = (n - k - 1) * μ`. -/
theorem errata_not_isSRGWith_243_198_199_200 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 243 198 199 200 := by
  intro h
  have hparam := IsSRGWith.param_eq G h (by decide : 0 < 243)
  omega

/-- The complement `bvsComplGraph i` of the Berlekamp–van Lint–Seidel graph is not strongly regular
with parameters `(243, 198, 199, 200)`. -/
theorem errata_bvsComplGraph_not_srg_198 (i : Fin 12) [DecidableRel (bvsComplGraph i).Adj] :
    ¬ (bvsComplGraph i).IsSRGWith 243 198 199 200 :=
  not_bvsComplGraph_isSRGWith_198 i

/-- Repaired strongly regular parameters of `G = bvsComplGraph i`: as the complement of
`SRG(243, 22, 1, 2)`, `bvsComplGraph i` has degree `243 - 22 - 1 = 220` and parameters
`(243, 220, 199, 200)`. -/
theorem errata_bvsComplGraph_srg_repaired (i : Fin 12) [DecidableRel (bvsComplGraph i).Adj] :
    (bvsComplGraph i).IsSRGWith 243 220 199 200 :=
  bvsComplGraph_isSRGWith i

end SrgParameterDiscrepancy

/-! ### 3. Discrepancy 3 (`lines 181–185`): Delsarte Clique Bound vs. Hoffman Chromatic Bound -/

section DelsarteHoffmanDiscrepancy

/-- Counterexample to applying `ω(G) ≤ 1 - k / s` to arbitrary connected `k`-regular simple graphs:
the triangular prism `(cycleGraph 6)ᶜ` is connected and `3`-regular on `Fin 6` with least adjacency
eigenvalue `s = -2`, yet `1 - 3 / (-2) = 5 / 2 < 3 = (cycleGraph 6)ᶜ.cliqueNum`. -/
theorem errata_regular_delsarte_clique_disproof :
    (cycleGraph 6)ᶜ.Connected ∧
      (cycleGraph 6)ᶜ.IsRegularOfDegree 3 ∧
      ((cycleGraph 6)ᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 6) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -2 ∧
      (cycleGraph 6)ᶜ.cliqueNum = 3 ∧
      1 - (3 : ℝ) / (-2) = 5 / 2 ∧
      1 - (3 : ℝ) / (-2) < ((cycleGraph 6)ᶜ.cliqueNum : ℝ) := by
  refine ⟨connected_compl_cycleGraph_six, isRegularOfDegree_compl_cycleGraph_six, ?_,
    cliqueNum_compl_cycleGraph_six, by norm_num, ?_⟩
  · exact eigenvalues₀_last_compl_cycleGraph_six
  · rw [cliqueNum_compl_cycleGraph_six]
    norm_num

/-- Explicit refutation of the universal regular-graph clique inequality on `Fin 6`: not every
connected `k`-regular graph (`1 ≤ k`) satisfies `ω(G) ≤ 1 - k / s` for its least adjacency
eigenvalue `s`. -/
theorem errata_not_forall_regular_cliqueNum_le_delsarte :
    ¬ (∀ (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (k : ℕ),
        1 ≤ k → G.Connected → G.IsRegularOfDegree k →
          (G.cliqueNum : ℝ) ≤
            1 - (k : ℝ) /
              ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
                ⟨Fintype.card (Fin 6) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)) := by
  intro h
  have h6 := h (cycleGraph 6)ᶜ 3 (by decide) connected_compl_cycleGraph_six
    isRegularOfDegree_compl_cycleGraph_six
  obtain ⟨_, _, heig, hclq, _, _⟩ := errata_regular_delsarte_clique_disproof
  rw [heig, hclq] at h6
  norm_num at h6

/-- **Repaired Delsarte clique bound (SRG parameter form)**: for every strongly regular graph
`G.IsSRGWith n k ℓ μ` with `0 < μ` and `k + 1 < n`, `(G.cliqueNum : ℝ) ≤ 1 - k / srgEigNeg k ℓ μ`
(with `srgEigNeg k ℓ μ < 0`). -/
theorem errata_srg_delsarte_clique_repaired {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / srgEigNeg k ℓ μ :=
  hG.cliqueNum_le_one_sub_div hμ hkn

/-- **Repaired Delsarte clique bound (least-eigenvalue form)**: for every strongly regular graph
`G.IsSRGWith n k ℓ μ` with `0 < μ` and `k + 1 < n`, the least adjacency eigenvalue `s` of `G`
equals `srgEigNeg k ℓ μ < 0` and satisfies `(G.cliqueNum : ℝ) ≤ 1 - k / s`. -/
theorem errata_srg_least_eigenvalue_clique_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let s := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt (by rw [hG.card]; omega) one_pos⟩
    s = srgEigNeg k ℓ μ ∧ s < 0 ∧ (G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / s := by
  intro hA s
  let last : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt (by rw [hG.card]; omega) one_pos⟩
  have hs_lt : srgEigNeg k ℓ μ < 0 := hG.srgEigNeg_lt_zero hμ hkn
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hmult_pos : 0 < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) :=
    hthree.eigenvalueMultiplicity_θ₂_pos
  have hmem_s : srgEigNeg k ℓ μ ∈ G.spectrumMultiset := by
    rw [hG.spectrumMultiset_eq hμ hkn]
    simp only [Multiset.mem_add, Multiset.mem_replicate]
    right
    exact ⟨hmult_pos.ne', trivial⟩
  have hle : s ≤ srgEigNeg k ℓ μ := by
    rw [spectrumMultiset_def, hA.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hmem_s
    obtain ⟨j, _, hj⟩ := hmem_s
    change hA.eigenvalues₀ last ≤ srgEigNeg k ℓ μ
    rw [← hj]
    exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt j.is_lt)
  have hlast_mem : s ∈ G.spectrumMultiset := by
    rw [spectrumMultiset_def, hA.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    exact ⟨last, Finset.mem_univ last, rfl⟩
  rw [hG.spectrumMultiset_eq hμ hkn] at hlast_mem
  have hge : srgEigNeg k ℓ μ ≤ s := by
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hlast_mem
    rcases hlast_mem with (⟨_, hk'⟩ | ⟨_, hr'⟩) | ⟨_, hs'⟩
    · linarith [hthree.lt_left, hthree.lt_right]
    · linarith [hthree.lt_left]
    · linarith
  have hs_eq : s = srgEigNeg k ℓ μ := le_antisymm hle hge
  refine ⟨hs_eq, hs_eq ▸ hs_lt, ?_⟩
  rw [hs_eq]
  exact hG.cliqueNum_le_one_sub_div hμ hkn

/-- **Repaired general regular-graph bound (Hoffman's chromatic lower bound)**: for every nonempty
finite `k`-regular simple graph `G` with `1 ≤ k` and least adjacency eigenvalue `μ`, `μ < 0` and
`1 - k / μ ≤ (G.chromaticNumber.toNat : ℝ)`. -/
theorem errata_regular_hoffman_chromatic_repaired {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μ := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    1 - (k : ℝ) / μ ≤ (G.chromaticNumber.toNat : ℝ) := by
  intro hA μ
  have hμ_lt : μ < 0 := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hμ_ne : μ ≠ 0 := hμ_lt.ne
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdenom_pos : 0 < (k : ℝ) - μ := by linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcov_nat : Fintype.card V ≤ G.indepNum * G.chromaticNumber.toNat := by
    have h := Gᶜ.card_le_cliqueNum_mul_cliqueCoverNumber
    rwa [cliqueNum_compl, cliqueCoverNumber_def, compl_compl] at h
  have hcov : (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) * (G.chromaticNumber.toNat : ℝ) := by
    exact_mod_cast hcov_nat
  have hhoff : (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * μ / ((k : ℝ) - μ) :=
    G.indepNum_le_hoffman_ratio hreg hk
  have hmul_indep : (G.indepNum : ℝ) * ((k : ℝ) - μ) ≤ (Fintype.card V : ℝ) * (-μ) := by
    have h1 := (le_div_iff₀ hdenom_pos).mp hhoff
    linarith
  have hchi_nonneg : (0 : ℝ) ≤ G.chromaticNumber.toNat := Nat.cast_nonneg _
  have hchain : (Fintype.card V : ℝ) * ((k : ℝ) - μ) ≤
      (Fintype.card V : ℝ) * (-μ * (G.chromaticNumber.toNat : ℝ)) := by
    calc
      (Fintype.card V : ℝ) * ((k : ℝ) - μ)
          ≤ ((G.indepNum : ℝ) * (G.chromaticNumber.toNat : ℝ)) * ((k : ℝ) - μ) :=
            mul_le_mul_of_nonneg_right hcov hdenom_pos.le
      _ = ((G.indepNum : ℝ) * ((k : ℝ) - μ)) * (G.chromaticNumber.toNat : ℝ) := by ring
      _ ≤ ((Fintype.card V : ℝ) * (-μ)) * (G.chromaticNumber.toNat : ℝ) :=
            mul_le_mul_of_nonneg_right hmul_indep hchi_nonneg
      _ = (Fintype.card V : ℝ) * (-μ * (G.chromaticNumber.toNat : ℝ)) := by ring
  have hstep : (k : ℝ) - μ ≤ -μ * (G.chromaticNumber.toNat : ℝ) :=
    le_of_mul_le_mul_left hchain hn_pos
  have hdiv : ((k : ℝ) - μ) / (-μ) ≤ (G.chromaticNumber.toNat : ℝ) :=
    (div_le_iff₀ (neg_pos.mpr hμ_lt)).mpr (by linarith)
  have heq : 1 - (k : ℝ) / μ = ((k : ℝ) - μ) / (-μ) := by
    field_simp [hμ_ne]
    ring
  exact heq.trans_le hdiv

end DelsarteHoffmanDiscrepancy

/-! ### 4. Discrepancy 4 (`lines 194–199`): $\omega(H) \le 45$ vs. $\omega(G) \le 45$ -/

section CliqueCoverDiscrepancy

private lemma connected_compl_cycleGraph_243 : (cycleGraph 243)ᶜ.Connected := by
  have hreg2 : (cycleGraph 243).IsRegularOfDegree 2 :=
    fun _ ↦ cycleGraph_degree_three_le (n := 240)
  have hreg : (cycleGraph 243)ᶜ.IsRegularOfDegree 240 := by
    simpa using hreg2.compl
  refine ⟨fun u v ↦ ?_⟩
  have hcard_u : ((cycleGraph 243)ᶜ.neighborFinset u).card = 240 := by
    rw [card_neighborFinset_eq_degree]
    exact hreg u
  have hcard_v : ((cycleGraph 243)ᶜ.neighborFinset v).card = 240 := by
    rw [card_neighborFinset_eq_degree]
    exact hreg v
  have hunion :
      ((cycleGraph 243)ᶜ.neighborFinset u ∪ (cycleGraph 243)ᶜ.neighborFinset v).card ≤ 243 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 243)
  have hsum := Finset.card_union_add_card_inter
    ((cycleGraph 243)ᶜ.neighborFinset u) ((cycleGraph 243)ᶜ.neighborFinset v)
  have hinter_pos :
      0 < ((cycleGraph 243)ᶜ.neighborFinset u ∩ (cycleGraph 243)ᶜ.neighborFinset v).card := by
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
  exact (Adj.reachable hw.1).trans (Adj.reachable hw.2.symm)

private lemma colorable_three_cycleGraph_243 : (cycleGraph 243).Colorable 3 := by
  refine ⟨Coloring.mk (fun u : Fin 243 ↦ ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv heq
  have hmod_eq : u.val % 3 = v.val % 3 := congrArg Fin.val heq
  have hstep : ∀ a b : Fin 243, a - b = 1 → a.val % 3 = (b.val + 1) % 3 := fun a b hab ↦ by
    have ha : a = b + 1 := (sub_eq_iff_eq_add.mp hab).trans (add_comm 1 b)
    calc
      a.val % 3 = (b + 1).val % 3 := by rw [← ha]
      _ = ((b.val + (1 : Fin 243).val) % 243) % 3 := by rw [Fin.val_add]
      _ = (b.val + 1) % 3 := Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)
  rcases cycleGraph_adj.mp huv with huv1 | hvu1
  · have hm := hstep u v huv1
    omega
  · have hm := hstep v u hvu1
    omega

private lemma not_colorable_two_cycleGraph_243 : ¬ (cycleGraph 243).Colorable 2 := by
  rintro ⟨c⟩
  have hparity : ∀ k : ℕ, (hk : k < 243) → (c ⟨k, hk⟩).val = ((c 0).val + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin 243) = 0 := rfl
      have hlt : (c 0).val < 2 := (c 0).is_lt
      rw [h0]
      omega
    | succ k ih =>
      intro hk
      have hk_lt : k < 243 := Nat.lt_of_succ_lt hk
      have hadj : (cycleGraph 243).Adj ⟨k, hk_lt⟩ ⟨k + 1, hk⟩ := by
        rw [cycleGraph_adj]
        right
        ext
        rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (Nat.le_succ k))]
        simp
      have hne : (c ⟨k, hk_lt⟩).val ≠ (c ⟨k + 1, hk⟩).val := fun hv ↦
        c.valid hadj (Fin.ext hv)
      have h1 := ih hk_lt
      have hlt1 : (c ⟨k, hk_lt⟩).val < 2 := (c ⟨k, hk_lt⟩).is_lt
      have hlt2 : (c ⟨k + 1, hk⟩).val < 2 := (c ⟨k + 1, hk⟩).is_lt
      omega
  have hlast := hparity 242 (by decide)
  have hlt0 : (c 0).val < 2 := (c 0).is_lt
  have heq : c ⟨242, by decide⟩ = c 0 := Fin.ext (by omega)
  have hadj_end : (cycleGraph 243).Adj ⟨242, by decide⟩ 0 := by
    decide
  exact c.valid hadj_end heq

private lemma chromaticNumber_cycleGraph_243 : (cycleGraph 243).chromaticNumber = 3 := by
  have hle : (cycleGraph 243).chromaticNumber ≤ 3 :=
    colorable_three_cycleGraph_243.chromaticNumber_le
  have hgt2 : (2 : ℕ∞) < (cycleGraph 243).chromaticNumber :=
    not_le.mp fun h2 ↦ not_colorable_two_cycleGraph_243 (chromaticNumber_le_iff_colorable.mp h2)
  exact le_antisymm hle (Order.add_one_le_of_lt hgt2)

private lemma cliqueNum_cycleGraph_243 : (cycleGraph 243).cliqueNum = 2 := by
  have hge : 2 ≤ (cycleGraph 243).cliqueNum := by
    have hclq : (cycleGraph 243).IsClique (({0, 1} : Finset (Fin 243)) : Set (Fin 243)) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hne | decide
    exact (by decide : ({0, 1} : Finset (Fin 243)).card = 2) ▸ hclq.card_le_cliqueNum
  have hle : (cycleGraph 243).cliqueNum ≤ 2 := by
    obtain ⟨S, hS⟩ := (cycleGraph 243).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_contra! hgt
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsub : S.erase u ⊆ (cycleGraph 243).neighborFinset u := fun w hw ↦ by
      rw [Finset.mem_erase] at hw
      rw [mem_neighborFinset]
      exact hS.isClique hu hw.2 hw.1.symm
    have herase_card : 2 ≤ (S.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      omega
    have hn_card : ((cycleGraph 243).neighborFinset u).card = 2 := by
      rw [card_neighborFinset_eq_degree]
      exact cycleGraph_degree_three_le
    have heq_set : S.erase u = (cycleGraph 243).neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [cycleGraph_neighborFinset] at heq_set
    have hm_sub_e : u - 1 ∈ S.erase u := by rw [heq_set]; simp
    have hm_add_e : u + 1 ∈ S.erase u := by rw [heq_set]; simp
    have hm_sub : u - 1 ∈ S := Finset.mem_of_mem_erase hm_sub_e
    have hm_add : u + 1 ∈ S := Finset.mem_of_mem_erase hm_add_e
    have hne_nb : u - 1 ≠ u + 1 := by
      intro h
      have h2 : (0 : Fin 243) = 2 := by
        calc
          (0 : Fin 243) = (u - 1) - (u - 1) := (sub_self _).symm
          _ = (u + 1) - (u - 1) := by rw [h]
          _ = 2 := by rw [add_sub_sub_cancel]; decide
      exact (by decide : (0 : Fin 243) ≠ 2) h2
    have hadj_nb := hS.isClique hm_sub hm_add hne_nb
    rcases cycleGraph_adj.mp hadj_nb with h1 | h2
    · have hbad : (-2 : Fin 243) = 1 := by
        rw [← h1, ← neg_sub, add_sub_sub_cancel]
        decide
      exact (by decide : (-2 : Fin 243) ≠ 1) hbad
    · have hbad : (2 : Fin 243) = 1 := by
        calc
          (2 : Fin 243) = (u + 1) - (u - 1) := by
            rw [add_sub_sub_cancel]
            decide
          _ = 1 := h2
      exact (by decide : (2 : Fin 243) ≠ 1) hbad
  exact le_antisymm hle hge

/-- Counterexample on `Fin 243` showing that `ω(H) ≤ 45` does not imply `θ(Hᶜ) ≥ 5`, even when `H`
is connected and regular with connected regular complement: `cycleGraph 243` is connected and
`2`-regular with connected `240`-regular complement and `ω(cycleGraph 243) = 2 ≤ 45`, yet
`cliqueCoverNumber (cycleGraph 243)ᶜ = 3` (`< 5`). -/
theorem errata_clique_compl_theta_disproof :
    (cycleGraph 243).Connected ∧
      (cycleGraph 243).IsRegularOfDegree 2 ∧
      (cycleGraph 243)ᶜ.Connected ∧
      (cycleGraph 243)ᶜ.IsRegularOfDegree 240 ∧
      (cycleGraph 243).cliqueNum = 2 ∧
      (cycleGraph 243).cliqueNum ≤ 45 ∧
      cliqueCoverNumber (cycleGraph 243)ᶜ = 3 ∧
      (cliqueCoverNumber (cycleGraph 243)ᶜ).toNat < 5 := by
  have hreg : (cycleGraph 243).IsRegularOfDegree 2 :=
    fun _ ↦ cycleGraph_degree_three_le (n := 240)
  have hreg_c : (cycleGraph 243)ᶜ.IsRegularOfDegree 240 := by
    simpa using hreg.compl
  have hclq := cliqueNum_cycleGraph_243
  have htheta : cliqueCoverNumber (cycleGraph 243)ᶜ = 3 := by
    rw [cliqueCoverNumber_def, compl_compl, chromaticNumber_cycleGraph_243]
  refine ⟨connected_cycleGraph_add_one, hreg, connected_compl_cycleGraph_243, hreg_c,
    hclq, by omega, htheta, ?_⟩
  rw [htheta]
  decide

/-- Existential disproof on `243`-vertex connected simple graphs: there exists a connected simple
graph `H : SimpleGraph (Fin 243)` with connected complement and `H.cliqueNum ≤ 45` whose complement
satisfies `(cliqueCoverNumber Hᶜ).toNat < 5`. -/
theorem errata_exists_graph_243_clique_le_45_compl_theta_lt_five :
    ∃ H : SimpleGraph (Fin 243),
      H.Connected ∧ Hᶜ.Connected ∧ H.cliqueNum ≤ 45 ∧ (cliqueCoverNumber Hᶜ).toNat < 5 := by
  obtain ⟨hconn, _, hconn_c, _, _, hclq, _, hlt⟩ := errata_clique_compl_theta_disproof
  exact ⟨cycleGraph 243, hconn, hconn_c, hclq, hlt⟩

/-- **Repaired clique-to-clique-cover implication on `243`-vertex graphs**: for any simple graph `G`
on `243` vertices, `G.cliqueNum ≤ 45` (not `Gᶜ.cliqueNum ≤ 45`) implies
`6 ≤ (cliqueCoverNumber G).toNat` and hence `5 ≤ (cliqueCoverNumber G).toNat`. -/
theorem errata_card_243_clique_implies_theta_repaired {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 243) (hω : G.cliqueNum ≤ 45) :
    6 ≤ (cliqueCoverNumber G).toNat ∧ 5 ≤ (cliqueCoverNumber G).toNat := by
  have hmul := G.card_le_cliqueNum_mul_cliqueCoverNumber
  rw [hcard] at hmul
  have h45 : 243 ≤ 45 * (cliqueCoverNumber G).toNat :=
    hmul.trans (Nat.mul_le_mul_right _ hω)
  omega

/-- **Repaired sharp implication on `G = bvsComplGraph i`**: `(bvsComplGraph i).cliqueNum ≤ 45`
forces `6 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat`. -/
theorem errata_bvsComplGraph_clique_implies_theta_repaired (i : Fin 12)
    (hω : (bvsComplGraph i).cliqueNum ≤ 45) :
    6 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat :=
  (errata_card_243_clique_implies_theta_repaired (bvsComplGraph_card i) hω).1

/-- **Repaired stated implication on `G = bvsComplGraph i`**: `(bvsComplGraph i).cliqueNum ≤ 45`
forces `5 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat`. -/
theorem errata_bvsComplGraph_clique_implies_five_le_theta_repaired (i : Fin 12)
    (hω : (bvsComplGraph i).cliqueNum ≤ 45) :
    5 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat :=
  (errata_card_243_clique_implies_theta_repaired (bvsComplGraph_card i) hω).2

/-- Unconditional repaired bounds on `G = bvsComplGraph i`: `ω(G) ≤ 45`, `6 ≤ θ(G)`, and
`5 ≤ θ(G)`. -/
theorem errata_bvsComplGraph_theta_repaired (i : Fin 12) :
    (bvsComplGraph i).cliqueNum ≤ 45 ∧
      6 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat ∧
      5 ≤ (cliqueCoverNumber (bvsComplGraph i)).toNat :=
  ⟨cliqueNum_bvsComplGraph_le i, six_le_cliqueCoverNumber_bvsComplGraph i,
    five_le_cliqueCoverNumber_bvsComplGraph i⟩

end CliqueCoverDiscrepancy

end Papers.arxiv_2609_11500
