module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushko Chattopadhyay, Ambuj, Rakesh Das,
   Smritikana Patra, Chitrak Roychowdhury, Manik Banik, Amit Mukherjee, "Conclusive
   Identification Via Noisy Classical Channel: Superactivation and Quantum Advantage",
   arXiv:2604.00089 (v1), https://arxiv.org/abs/2604.00089v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00089.Defs
public import PaperLib.Combinatorics.SimpleGraph.CoNormalProduct
public import PaperLib.Combinatorics.SetFamily.OrthogonalityGraphBound

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling of Quantum Advantage: Co-Normal Product Channels and Newman Graphs

This module formalizes Section 4.3 of `arXiv:2604.00089v1` under standard Lean axioms:

1. **Co-normal product channels and polynomial scaling**: `coNormalPowChannel`,
   `theo8_coNormalPow_channel`, and `theo8_quantumAdvantageRatio_unbounded`, showing that $m$-fold
   co-normal product channels preserve $c_\circ = 0$ and $\mathrm{ci}_\circ = 0$ while amplifying
   the quantum advantage ratio by at least $(\chi_f(\mathtt{S}_N) / \xi(\mathtt{S}_N))^m$,
   diverging to $+\infty$.
2. **Newman states and Newman graphs**: the sign encoding `boolSign`, the literal even-parity
   Newman graph `newmanEvenGraph d` (cardinality $2^{d-1}$), and the antipodally ray-normalized
   Newman graph `newmanRayGraph d` (cardinality $2^{d-2}$), with exact independence-number and
   orthogonal-rank relations to `SimpleGraph.orthogonalityGraph d`.
3. **Diameter and non-isolation**: constructive midpoint proof of extended diameter at most $2$
   and exact diameter $2$ (`lemma2_diam_newmanEvenGraph` for positive multiples of $4$,
   `lemma2_diam_newmanRayGraph` for multiples of $4$ exceeding $4$, and `newmanRayGraph_four_eq_top`
   showing $\mathrm{diam} = 1$ at $d = 4$).
4. **Exponential scaling and amplification**: `theo9_newmanRayGraph_exponential_advantage` and
   `theo9_newmanEvenGraph_exponential_advantage` proving
   $\mathtt{QA}(N_d) \ge \frac{1}{d}(200/199)^d$ with $c_\circ(N_d) = 0$ and
   $\mathrm{ci}_\circ(N_d) = 0$, co-normal amplification of Newman channels
   (`theo8_newmanRayGraph_amplification`, `newmanRayGraph_1600_amplification_witness`), and the
   verified $d = 4$ discrepancy witness (`newman_even_vs_ray_counterexample_four`).

## Main declarations

- `coNormalPowChannel`, `isSNFC_coNormalPowChannel`, `supportGraph_coNormalPowChannel`,
  `theo8_coNormalPow_channel`, `theo8_quantumAdvantageRatio_unbounded`.
- `boolSign`, `four_dvd_sum_boolSign_iff_even_negCount`,
  `orthogonalityGraph_adj_iff_sum_boolSign_mul_eq_zero`.
- `NewmanEvenState`, `newmanEvenGraph`, `NewmanRayState`, `newmanRayGraph`,
  `card_newmanEvenState`, `card_newmanRayState`.
- `indepNum_newmanEvenGraph`, `indepNum_newmanRayGraph`, `orthogonalRank_newmanEvenGraph`,
  `orthogonalRank_newmanRayGraph`.
- `not_isIsolated_newmanEvenGraph`, `not_isIsolated_newmanRayGraph`,
  `lemma2_ediam_newmanEvenGraph_le_two`, `lemma2_diam_newmanEvenGraph`,
  `lemma2_ediam_newmanRayGraph_le_two`, `lemma2_diam_newmanRayGraph`.
- `theo9_newmanRayGraph_exponential_advantage`, `theo9_newmanEvenGraph_exponential_advantage`,
  `theo8_newmanRayGraph_amplification`, `newmanRayGraph_1600_amplification_witness`,
  `newman_even_vs_ray_counterexample_four`.

## Source correspondence

In `arXiv.tex` (`arXiv:2604.00089v1`):
- Section 4.3.1, Definition 15 and Theorem 8 (`arXiv.tex:1017–1059`): `coNormalPowChannel`,
  `theo8_coNormalPow_channel`, `theo8_quantumAdvantageRatio_unbounded`.
- Section 4.3.2, Definition 16 (`arXiv.tex:1065–1073`): `NewmanEvenState`, `newmanEvenGraph`,
  `NewmanRayState`, `newmanRayGraph`.
- Section 4.3.2, Lemma 2 (`arXiv.tex:1078–1101`): `lemma2_ediam_newmanEvenGraph_le_two`,
  `lemma2_diam_newmanEvenGraph`, `lemma2_ediam_newmanRayGraph_le_two`,
  `lemma2_diam_newmanRayGraph`.
- Section 4.3.2, Theorem 9 and amplification remark (`arXiv.tex:1104–1138`):
  `theo9_newmanRayGraph_exponential_advantage`, `theo9_newmanEvenGraph_exponential_advantage`,
  `theo8_newmanRayGraph_amplification`, `newmanRayGraph_1600_amplification_witness`.

## Formalization notes

- At `arXiv.tex:1068`, the source defines
  $\mathcal{N}_d = \{x \in \{\pm 1\}^d \mid \sum_i x_i \equiv 0 \pmod{4}\}$, which has cardinality
  $2^{d-1}$ and independence number $\alpha(\mathtt{H}_d)/2$
  (for $d = 4$, $|\mathcal{N}_4| = 8$ and $\alpha = 2$), whereas `arXiv.tex:1105` and `1125` state
  $|V(\mathtt{Y}_d)| = 2^{d-2}$ and $\alpha(\mathtt{Y}_d) = \alpha(\mathtt{H}_d)/4$, which hold
  for the antipodally ray-normalized Newman graph `newmanRayGraph d` (identifying $x$ with $-x$
  by fixing $x_0 = +1$). Furthermore, at $d = 4$ the ray-normalized graph is complete
  (`newmanRayGraph 4 = ⊤`, diameter $1$ rather than $2$, though $c_\circ(N_4) = 0$ still holds
  since diameter $\le 2$). Both models are formalized and the exact $d = 4$ discrepancy is
  verified in `newman_even_vs_ray_counterexample_four`.
-/

public section

namespace Papers.arxiv_2604_00089

open InformationTheory
open scoped BigOperators SimpleGraph symmDiff

/-! ### 1. Co-Normal Product Channel and Polynomial Scaling -/

section CoNormalScaling

/-- The canonical $m$-fold co-normal product channel $N^{\times m}$ associated to `N`, realized
as the canonical SNFC channel of `PaperLib.SimpleGraph.coNormalPow (supportGraph N) m`. -/
@[nolint defsWithUnderscore]
noncomputable def coNormalPowChannel {X : Type*} [Fintype X] (N : DiscreteChannel X X) (m : ℕ) :
    DiscreteChannel (Fin m → X) (Fin m → X) :=
  snfcOfGraph (PaperLib.SimpleGraph.coNormalPow (supportGraph N) m)

/-- Definitional unfolding of `coNormalPowChannel`. -/
theorem coNormalPowChannel_def {X : Type*} [Fintype X] (N : DiscreteChannel X X) (m : ℕ) :
    coNormalPowChannel N m =
      snfcOfGraph (PaperLib.SimpleGraph.coNormalPow (supportGraph N) m) := by rfl

/-- Every $m$-fold co-normal product channel is SNFC. -/
theorem isSNFC_coNormalPowChannel {X : Type*} [Fintype X] (N : DiscreteChannel X X) (m : ℕ) :
    IsSNFC (coNormalPowChannel N m) := by
  rw [coNormalPowChannel_def]
  exact isSNFC_snfcOfGraph _

/-- The support graph of `coNormalPowChannel N m` is
`PaperLib.SimpleGraph.coNormalPow (supportGraph N) m`. -/
@[simp, grind =]
theorem supportGraph_coNormalPowChannel {X : Type*} [Fintype X] (N : DiscreteChannel X X)
    (m : ℕ) :
    supportGraph (coNormalPowChannel N m) =
      PaperLib.SimpleGraph.coNormalPow (supportGraph N) m := by
  rw [coNormalPowChannel_def]
  exact supportGraph_snfcOfGraph _

private lemma fractionalChromaticNumber_le_chromaticNumber_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) : G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  simpa using C.fractionalChromaticNumber_le

private lemma card_div_indepNum_le_fractionalChromaticNumber_aux {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ G.fractionalChromaticNumber := by
  have hα_pos : 0 < (G.indepNum : ℝ) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : 1 ≤ G.indepNum := by
      have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
        simp [SimpleGraph.IsIndepSet]
      simpa using hind.card_le_indepNum
    exact_mod_cast h1
  let μ : V → ℝ := fun _ ↦ 1 / (G.indepNum : ℝ)
  have hμ : G.IsFractionalClique μ := by
    rw [SimpleGraph.isFractionalClique_def]
    refine ⟨fun _ ↦ by positivity, fun S hS ↦ ?_⟩
    have hcard : S.card ≤ G.indepNum := (SimpleGraph.mem_indepSets_iff.mp hS).card_le_indepNum
    have hcardR : (S.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hcard
    calc ∑ _v ∈ S, μ _v = (S.card : ℝ) * (1 / (G.indepNum : ℝ)) := by simp [μ]
      _ = (S.card : ℝ) / (G.indepNum : ℝ) := by ring
      _ ≤ 1 := (div_le_one hα_pos).mpr hcardR
  have hsum : ∑ _v : V, μ _v = (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
    simp [μ, div_eq_mul_inv]
  rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hsum]
  exact SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- Multiplicative lower bound on the quantum advantage ratio for any channel whose support graph
is the $m$-fold co-normal power `PaperLib.SimpleGraph.coNormalPow (supportGraph N) m`:
$(\chi_f(\mathtt{S}_N) / \xi(\mathtt{S}_N))^m \le \mathtt{QA}(N_m)$. -/
theorem fractionalChromaticNumber_div_orthogonalRank_pow_le_quantumAdvantageRatio {X : Type*}
    [Fintype X] [Nonempty X] {N : DiscreteChannel X X} {m : ℕ}
    {Nm : DiscreteChannel (Fin m → X) (Fin m → X)}
    (hNm : supportGraph Nm = PaperLib.SimpleGraph.coNormalPow (supportGraph N) m) :
    ((supportGraph N).fractionalChromaticNumber / ((supportGraph N).orthogonalRank : ℝ)) ^ m ≤
      quantumAdvantageRatio Nm := by
  let G := supportGraph N
  have hξm_pos : (0 : ℝ) < ((PaperLib.SimpleGraph.coNormalPow G m).orthogonalRank : ℝ) := by
    exact_mod_cast (PaperLib.SimpleGraph.coNormalPow G m).orthogonalRank_pos
  have hξm_le : ((PaperLib.SimpleGraph.coNormalPow G m).orthogonalRank : ℝ) ≤
      (G.orthogonalRank : ℝ) ^ m := by
    exact_mod_cast PaperLib.SimpleGraph.orthogonalRank_coNormalPow_le G m
  have hχf_nonneg : 0 ≤ G.fractionalChromaticNumber := G.fractionalChromaticNumber_nonneg
  rw [quantumAdvantageRatio_def, hNm, div_pow]
  calc
    G.fractionalChromaticNumber ^ m / (G.orthogonalRank : ℝ) ^ m
      ≤ G.fractionalChromaticNumber ^ m /
          ((PaperLib.SimpleGraph.coNormalPow G m).orthogonalRank : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hχf_nonneg m) hξm_pos hξm_le
    _ = (PaperLib.SimpleGraph.coNormalPow G m).fractionalChromaticNumber /
          ((PaperLib.SimpleGraph.coNormalPow G m).orthogonalRank : ℝ) := by
        rw [PaperLib.SimpleGraph.fractionalChromaticNumber_coNormalPow G m]
    _ ≤ ((PaperLib.SimpleGraph.coNormalPow G m).chromaticNumber.toNat : ℝ) /
          ((PaperLib.SimpleGraph.coNormalPow G m).orthogonalRank : ℝ) :=
        div_le_div_of_nonneg_right
          (fractionalChromaticNumber_le_chromaticNumber_aux (PaperLib.SimpleGraph.coNormalPow G m))
          hξm_pos.le

/-- Any finite graph with extended diameter at most `2` and fractional-chromatic-to-orthogonal-rank
ratio strictly exceeding `1` has exact extended diameter `2` and chromatic number strictly below
`|X|`. -/
theorem ediam_eq_two_and_chromaticNumber_lt_card_of_one_lt_ratio {X : Type*} [Fintype X]
    [Nonempty X] {G : SimpleGraph X} (hdiam : G.ediam ≤ 2)
    (hgap : 1 < G.fractionalChromaticNumber / (G.orthogonalRank : ℝ)) :
    G.ediam = 2 ∧ G.chromaticNumber.toNat < Fintype.card X := by
  classical
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hξ_pos : (0 : ℝ) < (G.orthogonalRank : ℝ) := by exact_mod_cast G.orthogonalRank_pos
    have hcol : G.chromaticNumber ≤ Fintype.card X := G.colorable_of_fintype.chromaticNumber_le
    have hnat : G.chromaticNumber.toNat ≤ Fintype.card X := by
      rw [← ENat.natCast_le_natCast,
        ENat.natCast_toNat (lt_of_le_of_lt hcol (ENat.natCast_lt_top _)).ne]
      exact hcol
    have hle : G.fractionalChromaticNumber ≤ (G.orthogonalRank : ℝ) := by
      calc G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) :=
            fractionalChromaticNumber_le_chromaticNumber_aux G
        _ ≤ (Fintype.card X : ℝ) := by exact_mod_cast hnat
        _ = (G.orthogonalRank : ℝ) := by rw [htop, SimpleGraph.orthogonalRank_top]
    linarith [(div_le_one hξ_pos).mpr hle]
  obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : X, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall; push Not at hall
    exact hne_top (by ext u v; exact ⟨fun h ↦ h.ne, hall u v⟩)
  have hed : G.ediam = 2 := by
    have h2 : (2 : ℕ∞) ≤ G.edist u v := by
      by_contra hlt; push Not at hlt
      rw [← one_add_one_eq_two] at hlt
      rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp
          ((ENat.lt_add_one_iff ENat.one_ne_top).mp hlt) with hadj | heq
      · exact hnadj hadj
      · exact huv heq
    exact le_antisymm hdiam (h2.trans G.edist_le_ediam)
  have hcard2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  let e : {x : X // x ≠ v} ≃ Fin (Fintype.card X - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq])
  let c : X → Fin (Fintype.card X - 1) := fun x ↦ if h : x = v then e ⟨u, huv⟩ else e ⟨x, h⟩
  have hcol : G.Colorable (Fintype.card X - 1) := by
    refine ⟨SimpleGraph.Coloring.mk c fun {a b} hab hcab ↦ ?_⟩
    dsimp only [c] at hcab
    split_ifs at hcab with ha hb hb
    · exact hab.ne (ha.trans hb.symm)
    · have hbu : b = u := congrArg Subtype.val (e.injective hcab.symm)
      subst ha; subst hbu; exact hnadj hab.symm
    · have hau : a = u := congrArg Subtype.val (e.injective hcab)
      subst hb; subst hau; exact hnadj hab
    · exact hab.ne (congrArg Subtype.val (e.injective hcab))
  have hχle : G.chromaticNumber ≤ Fintype.card X - 1 := hcol.chromaticNumber_le
  have hχnat : G.chromaticNumber.toNat ≤ Fintype.card X - 1 := by
    rw [← ENat.natCast_le_natCast,
      ENat.natCast_toNat (lt_of_le_of_lt hχle (ENat.natCast_lt_top _)).ne]
    exact hχle
  exact ⟨hed, by omega⟩

/-- For any SNFC channel `N` with support-graph extended diameter at most `2`, unassisted
conclusive identification index `0`, and ratio $\chi_f(\mathtt{S}_N) / \xi(\mathtt{S}_N) > 1$,
every SNFC channel `Nm` whose support graph is
`PaperLib.SimpleGraph.coNormalPow (supportGraph N) m` ($m \ge 1$) has complete confusability graph,
zero single-shot zero-error capacity, zero unassisted conclusive identification index, and quantum
advantage ratio at least $(\chi_f(\mathtt{S}_N) / \xi(\mathtt{S}_N))^m > 1$. -/
theorem theo8_coNormalPow_channel {X : Type*} [Fintype X] [Nonempty X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) (hdiam : (supportGraph N).ediam ≤ 2)
    (hci : ciUnassisted N = 0)
    (hgap : 1 < (supportGraph N).fractionalChromaticNumber /
      ((supportGraph N).orthogonalRank : ℝ))
    {m : ℕ} (hm : 1 ≤ m) {Nm : DiscreteChannel (Fin m → X) (Fin m → X)}
    (hNm_snfc : IsSNFC Nm)
    (hNm_supp : supportGraph Nm = PaperLib.SimpleGraph.coNormalPow (supportGraph N) m) :
    (confusabilityGraph Nm = ⊤ ∧ singleShotZeroErrorCap Nm = 0) ∧
      ciUnassisted Nm = 0 ∧
      ((supportGraph N).fractionalChromaticNumber / ((supportGraph N).orthogonalRank : ℝ)) ^ m ≤
        quantumAdvantageRatio Nm ∧
      1 < quantumAdvantageRatio Nm := by
  have htop : confusabilityGraph Nm = ⊤ :=
    (prop3_confusabilityGraph_eq_top_iff_ediam_le_two hNm_snfc).mpr
      (hNm_supp ▸ PaperLib.SimpleGraph.ediam_coNormalPow_le_two hdiam m)
  have hcap : singleShotZeroErrorCap Nm = 0 :=
    (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top Nm).mpr htop
  have hci_m : ciUnassisted Nm = 0 := by
    rw [ciUnassisted_eq_zero_iff_no_isolated hNm_snfc, hNm_supp]
    exact PaperLib.SimpleGraph.not_isIsolated_coNormalPow hm
      ((ciUnassisted_eq_zero_iff_no_isolated hN).mp hci)
  have hpow := fractionalChromaticNumber_div_orthogonalRank_pow_le_quantumAdvantageRatio hNm_supp
  exact ⟨⟨htop, hcap⟩, hci_m, hpow, lt_of_lt_of_le (one_lt_pow₀ hgap (by omega)) hpow⟩

/-- Unbounded polynomial scaling of quantum advantage via $m$-fold co-normal product channels:
`coNormalPowChannel N m` preserves $c_\circ = 0$ and $\mathrm{ci}_\circ = 0$ for every $m \ge 1$
while its quantum advantage ratio diverges to $+\infty$ as $m \to \infty$. -/
theorem theo8_quantumAdvantageRatio_unbounded {X : Type*} [Fintype X] [Nonempty X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) (hdiam : (supportGraph N).ediam ≤ 2)
    (hci : ciUnassisted N = 0)
    (hgap : 1 < (supportGraph N).fractionalChromaticNumber /
      ((supportGraph N).orthogonalRank : ℝ)) :
    (∀ m : ℕ, 1 ≤ m →
      confusabilityGraph (coNormalPowChannel N m) = ⊤ ∧
        singleShotZeroErrorCap (coNormalPowChannel N m) = 0 ∧
        ciUnassisted (coNormalPowChannel N m) = 0) ∧
    Filter.Tendsto (fun m : ℕ ↦ quantumAdvantageRatio (coNormalPowChannel N m))
      Filter.atTop Filter.atTop ∧
    ∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧ B ≤ quantumAdvantageRatio (coNormalPowChannel N m) := by
  have hpres : ∀ m : ℕ, 1 ≤ m →
      confusabilityGraph (coNormalPowChannel N m) = ⊤ ∧
        singleShotZeroErrorCap (coNormalPowChannel N m) = 0 ∧
        ciUnassisted (coNormalPowChannel N m) = 0 := fun m hm ↦ by
    have h := theo8_coNormalPow_channel hN hdiam hci hgap hm
      (isSNFC_coNormalPowChannel N m) (supportGraph_coNormalPowChannel N m)
    exact ⟨h.1.1, h.1.2, h.2.1⟩
  have htend : Filter.Tendsto (fun m : ℕ ↦ quantumAdvantageRatio (coNormalPowChannel N m))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono
      (fun m ↦ fractionalChromaticNumber_div_orthogonalRank_pow_le_quantumAdvantageRatio
        (supportGraph_coNormalPowChannel N m))
      (tendsto_pow_atTop_atTop_of_one_lt hgap)
  refine ⟨hpres, htend, fun B ↦ ?_⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop B)
  exact ⟨max M 1, le_max_right M 1, hM (max M 1) (le_max_left M 1)⟩

end CoNormalScaling

/-! ### 2. Sign Encoding, Newman States, and Newman Graphs -/

section NewmanDefs

/-- Sign encoding mapping `false ↦ +1` and `true ↦ -1`. -/
@[nolint defsWithUnderscore]
def boolSign (b : Bool) : ℤ := if b then -1 else 1

/-- Definitional unfolding of `boolSign`. -/
theorem boolSign_def (b : Bool) : boolSign b = if b then -1 else 1 := by rfl

/-- Evaluation of `boolSign` at `false`. -/
@[simp, grind =]
theorem boolSign_false : boolSign false = 1 := by rfl

/-- Evaluation of `boolSign` at `true`. -/
@[simp, grind =]
theorem boolSign_true : boolSign true = -1 := by rfl

/-- Coordinate sum of sign-encoded Boolean vectors in terms of the number of `true` (`-1`)
entries. -/
theorem sum_boolSign_eq {d : ℕ} (x : Fin d → Bool) :
    ∑ i : Fin d, boolSign (x i) =
      (d : ℤ) - 2 * ((Finset.univ.filter fun i : Fin d ↦ x i = true).card : ℤ) := by
  have hterm : ∀ i : Fin d,
      boolSign (x i) = (1 : ℤ) - 2 * (if x i = true then (1 : ℤ) else 0) := fun i ↦ by
    cases x i <;> simp [boolSign_def]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]

/-- When `4 ∣ d`, the coordinate sum $\sum_i \mathrm{sign}(x_i)$ is divisible by `4` iff `x` has
an even number of `true` (`-1`) entries. -/
theorem four_dvd_sum_boolSign_iff_even_negCount {d : ℕ} (h4 : 4 ∣ d) (x : Fin d → Bool) :
    (4 : ℤ) ∣ ∑ i : Fin d, boolSign (x i) ↔
      Even (Finset.univ.filter fun i : Fin d ↦ x i = true).card := by
  rw [sum_boolSign_eq]
  rcases h4 with ⟨k, rfl⟩
  set c : ℕ := (Finset.univ.filter fun i : Fin (4 * k) ↦ x i = true).card
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨(k - q).toNat, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨(k : ℤ) - (r : ℤ), by omega⟩⟩

/-- Signed inner product in terms of Hamming distance:
$\sum_i \mathrm{sign}(x_i)\,\mathrm{sign}(y_i) = d - 2\,H(x, y)$. -/
theorem sum_boolSign_mul_eq {d : ℕ} (x y : Fin d → Bool) :
    ∑ i : Fin d, boolSign (x i) * boolSign (y i) = (d : ℤ) - 2 * (hammingDist x y : ℤ) := by
  have hterm : ∀ i : Fin d,
      boolSign (x i) * boolSign (y i) = (1 : ℤ) - 2 * (if x i ≠ y i then (1 : ℤ) else 0) :=
    fun i ↦ by cases x i <;> cases y i <;> simp [boolSign_def]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  rfl

/-- Vanishing signed inner product is equivalent to `2 * hammingDist x y = d`. -/
theorem sum_boolSign_mul_eq_zero_iff {d : ℕ} (x y : Fin d → Bool) :
    ∑ i : Fin d, boolSign (x i) * boolSign (y i) = 0 ↔ 2 * hammingDist x y = d := by
  rw [sum_boolSign_mul_eq]; omega

/-- Adjacency in `SimpleGraph.orthogonalityGraph d` is equivalent to distinctness and vanishing
signed inner product. -/
theorem orthogonalityGraph_adj_iff_sum_boolSign_mul_eq_zero {d : ℕ} {x y : Fin d → Bool} :
    (SimpleGraph.orthogonalityGraph d).Adj x y ↔
      x ≠ y ∧ ∑ i : Fin d, boolSign (x i) * boolSign (y i) = 0 := by
  rw [SimpleGraph.orthogonalityGraph_adj, sum_boolSign_mul_eq_zero_iff]

/-- Literal even-parity Newman states: Boolean vectors of length `d` with an even number of
`true` (`-1`) entries. -/
@[nolint defsWithUnderscore]
abbrev NewmanEvenState (d : ℕ) : Type :=
  {x : Fin d → Bool // Even (Finset.univ.filter fun i : Fin d ↦ x i = true).card}

/-- Every `NewmanEvenState d` is nonempty (inhabited by the all-`false` vector). -/
scoped instance instNonemptyNewmanEvenState (d : ℕ) : Nonempty (NewmanEvenState d) :=
  ⟨⟨fun _ ↦ false, by simp⟩⟩

/-- The literal even-parity Newman graph: induced subgraph of `SimpleGraph.orthogonalityGraph d`
on `NewmanEvenState d`. -/
@[nolint defsWithUnderscore]
def newmanEvenGraph (d : ℕ) : SimpleGraph (NewmanEvenState d) :=
  (SimpleGraph.orthogonalityGraph d).comap Subtype.val

/-- Definitional unfolding of `newmanEvenGraph`. -/
theorem newmanEvenGraph_def (d : ℕ) :
    newmanEvenGraph d = (SimpleGraph.orthogonalityGraph d).comap Subtype.val := by rfl

/-- Adjacency in `newmanEvenGraph d` is inherited from `SimpleGraph.orthogonalityGraph d`. -/
theorem newmanEvenGraph_adj_iff_orthogonalityGraph {d : ℕ} {x y : NewmanEvenState d} :
    (newmanEvenGraph d).Adj x y ↔ (SimpleGraph.orthogonalityGraph d).Adj x.1 y.1 := by rfl

/-- Adjacency characterization for `newmanEvenGraph d` in `simp` normal form. -/
@[simp, grind =]
theorem newmanEvenGraph_adj {d : ℕ} {x y : NewmanEvenState d} :
    (newmanEvenGraph d).Adj x y ↔ x ≠ y ∧ 2 * hammingDist x.1 y.1 = d := by
  rw [newmanEvenGraph_adj_iff_orthogonalityGraph, SimpleGraph.orthogonalityGraph_adj,
    Subtype.coe_ne_coe]

/-- Decidability of adjacency in `newmanEvenGraph d`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelNewmanEvenGraphAdj (d : ℕ) : DecidableRel (newmanEvenGraph d).Adj :=
  fun x y ↦ decidable_of_iff ((SimpleGraph.orthogonalityGraph d).Adj x.1 y.1)
    newmanEvenGraph_adj_iff_orthogonalityGraph.symm

/-- Ray-normalized Newman states: even-parity Newman states with first coordinate fixed to
`false` (`+1`), selecting one representative from each antipodal pair `{x, -x}`. -/
@[nolint defsWithUnderscore]
abbrev NewmanRayState (d : ℕ) [NeZero d] : Type :=
  {x : Fin d → Bool // x 0 = false ∧ Even (Finset.univ.filter fun i : Fin d ↦ x i = true).card}

/-- Every `NewmanRayState d` is nonempty (inhabited by the all-`false` vector). -/
scoped instance instNonemptyNewmanRayState (d : ℕ) [NeZero d] : Nonempty (NewmanRayState d) :=
  ⟨⟨fun _ ↦ false, rfl, by simp⟩⟩

/-- The ray-normalized Newman graph: induced subgraph of `SimpleGraph.orthogonalityGraph d` on
`NewmanRayState d`. -/
@[nolint defsWithUnderscore]
def newmanRayGraph (d : ℕ) [NeZero d] : SimpleGraph (NewmanRayState d) :=
  (SimpleGraph.orthogonalityGraph d).comap Subtype.val

/-- Definitional unfolding of `newmanRayGraph`. -/
theorem newmanRayGraph_def (d : ℕ) [NeZero d] :
    newmanRayGraph d = (SimpleGraph.orthogonalityGraph d).comap Subtype.val := by rfl

/-- Adjacency in `newmanRayGraph d` is inherited from `SimpleGraph.orthogonalityGraph d`. -/
theorem newmanRayGraph_adj_iff_orthogonalityGraph {d : ℕ} [NeZero d] {x y : NewmanRayState d} :
    (newmanRayGraph d).Adj x y ↔ (SimpleGraph.orthogonalityGraph d).Adj x.1 y.1 := by rfl

/-- Adjacency characterization for `newmanRayGraph d` in `simp` normal form. -/
@[simp, grind =]
theorem newmanRayGraph_adj {d : ℕ} [NeZero d] {x y : NewmanRayState d} :
    (newmanRayGraph d).Adj x y ↔ x ≠ y ∧ 2 * hammingDist x.1 y.1 = d := by
  rw [newmanRayGraph_adj_iff_orthogonalityGraph, SimpleGraph.orthogonalityGraph_adj,
    Subtype.coe_ne_coe]

/-- Decidability of adjacency in `newmanRayGraph d`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelNewmanRayGraphAdj (d : ℕ) [NeZero d] :
    DecidableRel (newmanRayGraph d).Adj :=
  fun x y ↦ decidable_of_iff ((SimpleGraph.orthogonalityGraph d).Adj x.1 y.1)
    newmanRayGraph_adj_iff_orthogonalityGraph.symm

private def boolCons {m : ℕ} (b : Bool) (t : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cons b t

private lemma negCount_boolCons {m : ℕ} (b : Bool) (t : Fin m → Bool) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ boolCons b t i = true).card =
      (if b = true then 1 else 0) + (Finset.univ.filter fun i : Fin m ↦ t i = true).card := by
  have h1 : (Finset.univ.filter fun i : Fin (m + 1) ↦ boolCons b t i = true).card =
      ∑ i : Fin (m + 1), if boolCons b t i = true then 1 else 0 := by simp
  rw [h1, Fin.sum_univ_succ]
  simp [boolCons]

/-- Canonical bijection `(Fin m → Bool) ≃ NewmanEvenState (m + 1)` fixing coordinate `0` from the
parity of the tail. -/
@[nolint defsWithUnderscore]
def newmanEvenStateEquiv (m : ℕ) : (Fin m → Bool) ≃ NewmanEvenState (m + 1) where
  toFun t :=
    ⟨boolCons (decide (¬ Even (Finset.univ.filter fun i : Fin m ↦ t i = true).card)) t, by
      rw [negCount_boolCons]
      by_cases h : Even (Finset.univ.filter fun i : Fin m ↦ t i = true).card
      · simp [h]
      · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
        rw [add_comm, Nat.even_add_one]
        exact h⟩
  invFun x := Fin.tail x.1
  left_inv t := by funext i; simp [boolCons, Fin.tail]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    have hcons : boolCons (x.1 0) (Fin.tail x.1) = x.1 := Fin.cons_self_tail x.1
    have hx := x.2
    rw [← hcons, negCount_boolCons] at hx
    have h0 : decide (¬ Even (Finset.univ.filter fun i : Fin m ↦ Fin.tail x.1 i = true).card) =
        x.1 0 := by
      cases hx0 : x.1 0
      · simp only [hx0, Bool.false_eq_true, ↓reduceIte, zero_add] at hx; simp [hx]
      · simp only [hx0, ↓reduceIte] at hx
        rw [add_comm, Nat.even_add_one] at hx
        simp [hx]
    rw [h0, hcons]

/-- For `1 ≤ d`, the cardinality of `NewmanEvenState d` is `2 ^ (d - 1)`. -/
theorem card_newmanEvenState {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (NewmanEvenState d) = 2 ^ (d - 1) := by
  cases d with
  | zero => omega
  | succ m => rw [← Fintype.card_congr (newmanEvenStateEquiv m)]; simp

/-- Canonical bijection `NewmanRayState (m + 1) ≃ NewmanEvenState m` dropping the fixed
coordinate `0`. -/
@[nolint defsWithUnderscore]
def newmanRayStateEquivEven (m : ℕ) : NewmanRayState (m + 1) ≃ NewmanEvenState m where
  toFun x :=
    ⟨Fin.tail x.1, by
      have hcons : boolCons (x.1 0) (Fin.tail x.1) = x.1 := Fin.cons_self_tail x.1
      have hx := x.2.2
      rw [← hcons, x.2.1, negCount_boolCons] at hx
      simpa using hx⟩
  invFun y := ⟨boolCons false y.1, rfl, by rw [negCount_boolCons]; simpa using y.2⟩
  left_inv x := Subtype.ext (by simpa [boolCons, x.2.1] using Fin.cons_self_tail x.1)
  right_inv y := Subtype.ext (by funext i; simp [boolCons, Fin.tail])

/-- For `2 ≤ d`, the cardinality of `NewmanRayState d` is `2 ^ (d - 2)`. -/
theorem card_newmanRayState {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    Fintype.card (NewmanRayState d) = 2 ^ (d - 2) := by
  cases d with
  | zero => omega
  | succ m =>
    rw [Fintype.card_congr (newmanRayStateEquivEven m), card_newmanEvenState (by omega)]
    rfl

end NewmanDefs

/-! ### 3. Exact Structural Relations to `SimpleGraph.orthogonalityGraph` -/

section StructuralRelations

private def negSet {d : ℕ} (x : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ x i = true

private lemma hammingDist_eq_card_symmDiff {d : ℕ} (x y : Fin d → Bool) :
    hammingDist x y = (negSet x ∆ negSet y).card := by
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, negSet]
  cases x i <;> cases y i <;> decide

private lemma even_hammingDist_iff {d : ℕ} (x y : Fin d → Bool) :
    Even (hammingDist x y) ↔ (Even (negSet x).card ↔ Even (negSet y).card) := by
  have h1 := (Finset.card_sdiff_add_card_inter (negSet x) (negSet y)).symm
  have h2 := (Finset.card_sdiff_add_card_inter (negSet y) (negSet x)).symm
  rw [Finset.inter_comm] at h2
  have h3 : (negSet x ∆ negSet y).card = (negSet x \ negSet y).card + (negSet y \ negSet x).card :=
    by rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hsum : (negSet x).card + (negSet y).card =
      hammingDist x y + 2 * (negSet x ∩ negSet y).card := by
    rw [hammingDist_eq_card_symmDiff]; omega
  have hev : Even ((negSet x).card + (negSet y).card) ↔ Even (hammingDist x y) := by
    rw [hsum, Nat.even_add]; simp
  rw [← hev, Nat.even_add]

private lemma even_negCount_iff_of_orthogonalityGraph_adj {d : ℕ} (h4 : 4 ∣ d)
    {x y : Fin d → Bool} (hadj : (SimpleGraph.orthogonalityGraph d).Adj x y) :
    Even (negSet x).card ↔ Even (negSet y).card := by
  rw [← even_hammingDist_iff]
  have hhd := (SimpleGraph.orthogonalityGraph_adj.mp hadj).2
  rcases h4 with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

private def flip0 {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x ⟨0, hd⟩ (!x ⟨0, hd⟩)

private lemma flip0_involutive {d : ℕ} (hd : 0 < d) : Function.Involutive (flip0 hd) := fun x ↦ by
  funext i; by_cases hi : i = ⟨0, hd⟩ <;> simp [flip0, hi]

private lemma hammingDist_flip0 {d : ℕ} (hd : 0 < d) (x y : Fin d → Bool) :
    hammingDist (flip0 hd x) (flip0 hd y) = hammingDist x y := by
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i = ⟨0, hd⟩ <;> simp [flip0, hi]

private lemma orthogonalityGraph_adj_flip0 {d : ℕ} (hd : 0 < d) (x y : Fin d → Bool) :
    (SimpleGraph.orthogonalityGraph d).Adj (flip0 hd x) (flip0 hd y) ↔
      (SimpleGraph.orthogonalityGraph d).Adj x y := by
  simp only [SimpleGraph.orthogonalityGraph_adj, hammingDist_flip0,
    (flip0_involutive hd).injective.ne_iff]

private lemma even_negCount_flip0_iff {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) :
    Even (negSet (flip0 hd x)).card ↔ ¬ Even (negSet x).card := by
  have hdist : hammingDist x (flip0 hd x) = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ x i ≠ flip0 hd x i) = {⟨0, hd⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hi : i = ⟨0, hd⟩ <;> simp [flip0, hi]
    exact congrArg Finset.card hfilt
  have hiff := even_hammingDist_iff x (flip0 hd x)
  rw [hdist] at hiff
  have h1 : ¬ Even (1 : ℕ) := by decide
  tauto

private def antipode {d : ℕ} (x : Fin d → Bool) : Fin d → Bool :=
  fun i ↦ !x i

private lemma antipode_involutive {d : ℕ} : Function.Involutive (@antipode d) := fun x ↦ by
  funext i; simp [antipode]

private lemma hammingDist_antipode_left {d : ℕ} (x y : Fin d → Bool) :
    hammingDist (antipode x) y = d - hammingDist x y := by
  have hunion : (Finset.univ.filter fun i : Fin d ↦ antipode x i ≠ y i) ∪
      (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      antipode]
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ antipode x i ≠ y i)
      (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, antipode] at hi1 hi2
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi1 hi2
  have hcard : hammingDist (antipode x) y + hammingDist x y = d := by
    calc hammingDist (antipode x) y + hammingDist x y
        = ((Finset.univ.filter fun i : Fin d ↦ antipode x i ≠ y i) ∪
            (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ = d := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma orthogonalityGraph_adj_antipode_left {d : ℕ} (hd : 0 < d) (x y : Fin d → Bool) :
    (SimpleGraph.orthogonalityGraph d).Adj (antipode x) y ↔
      (SimpleGraph.orthogonalityGraph d).Adj x y := by
  simp only [SimpleGraph.orthogonalityGraph_adj, hammingDist_antipode_left]
  have hle : hammingDist x y ≤ d := by
    simpa [hammingDist] using Finset.card_le_univ (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i)
  refine ⟨fun ⟨_, hdist⟩ ↦ ⟨fun hxy ↦ ?_, by omega⟩, fun ⟨_, hdist⟩ ↦ ⟨fun hxy ↦ ?_, by omega⟩⟩
  · subst hxy; simp [hammingDist_self] at hdist; omega
  · have hhd : hammingDist (antipode x) y = 0 := by rw [hxy, hammingDist_self]
    rw [hammingDist_antipode_left] at hhd; omega

private lemma orthogonalityGraph_adj_antipode_right {d : ℕ} (hd : 0 < d) (x y : Fin d → Bool) :
    (SimpleGraph.orthogonalityGraph d).Adj x (antipode y) ↔
      (SimpleGraph.orthogonalityGraph d).Adj x y := by
  rw [SimpleGraph.adj_comm, orthogonalityGraph_adj_antipode_left hd, SimpleGraph.adj_comm]

private lemma even_negCount_antipode_iff {d : ℕ} (h4 : 4 ∣ d) (x : Fin d → Bool) :
    Even (negSet (antipode x)).card ↔ Even (negSet x).card := by
  have hdist : hammingDist x (antipode x) = d := by
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ x i ≠ antipode x i) = Finset.univ := by
      ext i; simp [antipode]
    simp [hammingDist, hfilt]
  have hiff := even_hammingDist_iff x (antipode x)
  rw [hdist] at hiff
  rcases h4 with ⟨k, rfl⟩
  exact (hiff.mp ⟨2 * k, by omega⟩).symm

private lemma indepNum_two_fold_split {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f₀ f₁ : W → V)
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hdisj : ∀ u v, f₀ u ≠ f₁ v) (hcov : ∀ x : V, (∃ u, f₀ u = x) ∨ (∃ u, f₁ u = x))
    (h00 : ∀ u v, G.Adj (f₀ u) (f₀ v) ↔ H.Adj u v)
    (h11 : ∀ u v, G.Adj (f₁ u) (f₁ v) ↔ H.Adj u v)
    (h01 : ∀ u v, G.Adj (f₀ u) (f₁ v) → H.Adj u v) :
    2 * H.indepNum = G.indepNum := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨I, hIind, hIcard⟩ := H.exists_isNIndepSet_indepNum
    have hd : Disjoint (I.image f₀) (I.image f₁) := by
      rw [Finset.disjoint_left]
      rintro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨v, _, hvu⟩
      exact hdisj u v hvu.symm
    have hind : G.IsIndepSet ((I.image f₀ ∪ I.image f₁ : Finset V) : Set V) := by
      intro a ha b hb _ hadj
      rw [Finset.mem_coe, Finset.mem_union] at ha hb
      rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
      · rcases Finset.mem_image.mp ha0 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb0 with ⟨v, hv, rfl⟩
        have h := (h00 u v).mp hadj; exact hIind hu hv h.ne h
      · rcases Finset.mem_image.mp ha0 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb1 with ⟨v, hv, rfl⟩
        have h := h01 u v hadj; exact hIind hu hv h.ne h
      · rcases Finset.mem_image.mp ha1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb0 with ⟨v, hv, rfl⟩
        have h := h01 v u hadj.symm; exact hIind hv hu h.ne h
      · rcases Finset.mem_image.mp ha1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb1 with ⟨v, hv, rfl⟩
        have h := (h11 u v).mp hadj; exact hIind hu hv h.ne h
    have hcard : (I.image f₀ ∪ I.image f₁).card = 2 * H.indepNum := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hf₀,
        Finset.card_image_of_injective _ hf₁, hIcard]
      omega
    simpa [hcard] using hind.card_le_indepNum
  · obtain ⟨S, hSind, hScard⟩ := G.exists_isNIndepSet_indepNum
    let S₀ : Finset W := Finset.univ.filter fun u ↦ f₀ u ∈ S
    let S₁ : Finset W := Finset.univ.filter fun u ↦ f₁ u ∈ S
    have hS₀ : H.IsIndepSet (S₀ : Set W) := fun u hu v hv _ hadj ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have h := (h00 u v).mpr hadj; exact hSind hu.2 hv.2 h.ne h
    have hS₁ : H.IsIndepSet (S₁ : Set W) := fun u hu v hv _ hadj ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have h := (h11 u v).mpr hadj; exact hSind hu.2 hv.2 h.ne h
    have hsub : S ⊆ S₀.image f₀ ∪ S₁.image f₁ := fun x hx ↦ by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hcov x with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    calc G.indepNum = S.card := hScard.symm
      _ ≤ (S₀.image f₀ ∪ S₁.image f₁).card := Finset.card_le_card hsub
      _ ≤ (S₀.image f₀).card + (S₁.image f₁).card := Finset.card_union_le _ _
      _ ≤ S₀.card + S₁.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ H.indepNum + H.indepNum := Nat.add_le_add hS₀.card_le_indepNum hS₁.card_le_indepNum
      _ = 2 * H.indepNum := by omega

/-- For every positive multiple `d` of `4`, `newmanEvenGraph d` has independence number exactly
half that of `SimpleGraph.orthogonalityGraph d`. -/
theorem indepNum_newmanEvenGraph {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    2 * (newmanEvenGraph d).indepNum = (SimpleGraph.orthogonalityGraph d).indepNum := by
  refine indepNum_two_fold_split (fun u : NewmanEvenState d ↦ u.1)
    (fun u : NewmanEvenState d ↦ flip0 hd u.1) Subtype.val_injective
    ((flip0_involutive hd).injective.comp Subtype.val_injective)
    (fun u v heq ↦ (even_negCount_flip0_iff hd v.1).mp (heq ▸ u.2) v.2)
    (fun x ↦ ?_) (fun _ _ ↦ Iff.rfl) (fun u v ↦ orthogonalityGraph_adj_flip0 hd u.1 v.1)
    (fun u v hadj ↦ False.elim <| (even_negCount_flip0_iff hd v.1).mp
      ((even_negCount_iff_of_orthogonalityGraph_adj h4 hadj).mp u.2) v.2)
  by_cases hev : Even (negSet x).card
  · exact Or.inl ⟨⟨x, hev⟩, rfl⟩
  · exact Or.inr ⟨⟨flip0 hd x, (even_negCount_flip0_iff hd x).mpr hev⟩, flip0_involutive hd x⟩

/-- For every positive multiple `d` of `4`, `newmanRayGraph d` has independence number exactly
one quarter that of `SimpleGraph.orthogonalityGraph d`. -/
theorem indepNum_newmanRayGraph {d : ℕ} [NeZero d] (h4 : 4 ∣ d) :
    4 * (newmanRayGraph d).indepNum = (SimpleGraph.orthogonalityGraph d).indepNum := by
  have hd : 0 < d := NeZero.pos d
  let f₀ : NewmanRayState d → NewmanEvenState d := fun u ↦ ⟨u.1, u.2.2⟩
  let f₁ : NewmanRayState d → NewmanEvenState d :=
    fun u ↦ ⟨antipode u.1, (even_negCount_antipode_iff h4 u.1).mpr u.2.2⟩
  have h2 : 2 * (newmanRayGraph d).indepNum = (newmanEvenGraph d).indepNum := by
    refine indepNum_two_fold_split f₀ f₁
      (fun u v h ↦ Subtype.ext (congrArg (Subtype.val : NewmanEvenState d → _) h))
      (fun u v h ↦ Subtype.ext
        (antipode_involutive.injective (congrArg (Subtype.val : NewmanEvenState d → _) h)))
      (fun u v h ↦ by
        have h0 := congrFun (congrArg (Subtype.val : NewmanEvenState d → _) h) 0
        simp [f₀, f₁, antipode, u.2.1, v.2.1] at h0)
      (fun x ↦ ?_) (fun _ _ ↦ Iff.rfl)
      (fun u v ↦ by
        rw [newmanEvenGraph_adj_iff_orthogonalityGraph, newmanRayGraph_adj_iff_orthogonalityGraph,
          orthogonalityGraph_adj_antipode_left hd, orthogonalityGraph_adj_antipode_right hd])
      (fun u v hadj ↦ (orthogonalityGraph_adj_antipode_right hd u.1 v.1).mp hadj)
    cases hx0 : x.1 0
    · exact Or.inl ⟨⟨x.1, hx0, x.2⟩, rfl⟩
    · exact Or.inr ⟨⟨antipode x.1, by simp [antipode, hx0],
        (even_negCount_antipode_iff h4 x.1).mpr x.2⟩, Subtype.ext (antipode_involutive x.1)⟩
  have h4' := indepNum_newmanEvenGraph hd h4
  omega

/-- For every positive multiple `d` of `4`, the complex orthogonal rank of `newmanEvenGraph d`
is `d`. -/
theorem orthogonalRank_newmanEvenGraph {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (newmanEvenGraph d).orthogonalRank = d := by
  classical
  refine le_antisymm ?_ ?_
  · have hrep : (SimpleGraph.orthogonalityGraph d).HasOrthogonalRep d :=
      SimpleGraph.orthogonalRank_le_iff.mp (SimpleGraph.orthogonalRank_orthogonalityGraph hd h4).le
    obtain ⟨f, hf0, hforth⟩ := (SimpleGraph.hasOrthogonalRep_def _ _).mp hrep
    exact SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep
      ((SimpleGraph.hasOrthogonalRep_def _ _).mpr
        ⟨fun u ↦ f u.1, fun u ↦ hf0 u.1, fun u v huv ↦ hforth u.1 v.1 huv⟩)
  · let k := (newmanEvenGraph d).orthogonalRank
    obtain ⟨f, hf0, hforth⟩ :=
      (SimpleGraph.hasOrthogonalRep_def _ _).mp (newmanEvenGraph d).hasOrthogonalRep_orthogonalRank
    let g : (Fin d → Bool) → Fin k → ℂ := fun x ↦
      if h : Even (negSet x).card then f ⟨x, h⟩
      else f ⟨flip0 hd x, (even_negCount_flip0_iff hd x).mpr h⟩
    have hrep : (SimpleGraph.orthogonalityGraph d).HasOrthogonalRep k := by
      rw [SimpleGraph.hasOrthogonalRep_def]
      refine ⟨g, fun x ↦ by dsimp only [g]; split_ifs <;> exact hf0 _, fun x y hxy ↦ ?_⟩
      have hev := even_negCount_iff_of_orthogonalityGraph_adj h4 hxy
      dsimp only [g]
      split_ifs with hx hy hy
      · exact hforth ⟨x, hx⟩ ⟨y, hy⟩ hxy
      · exact absurd (hev.mp hx) hy
      · exact absurd (hev.mpr hy) hx
      · exact hforth ⟨flip0 hd x, _⟩ ⟨flip0 hd y, _⟩
          ((orthogonalityGraph_adj_flip0 hd x y).mpr hxy)
    calc d = (SimpleGraph.orthogonalityGraph d).orthogonalRank :=
          (SimpleGraph.orthogonalRank_orthogonalityGraph hd h4).symm
      _ ≤ k := SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep hrep

/-- For every positive multiple `d` of `4`, the complex orthogonal rank of `newmanRayGraph d` is
`d`. -/
theorem orthogonalRank_newmanRayGraph {d : ℕ} [NeZero d] (h4 : 4 ∣ d) :
    (newmanRayGraph d).orthogonalRank = d := by
  classical
  have hd : 0 < d := NeZero.pos d
  refine le_antisymm ?_ ?_
  · have hrep : (SimpleGraph.orthogonalityGraph d).HasOrthogonalRep d :=
      SimpleGraph.orthogonalRank_le_iff.mp (SimpleGraph.orthogonalRank_orthogonalityGraph hd h4).le
    obtain ⟨f, hf0, hforth⟩ := (SimpleGraph.hasOrthogonalRep_def _ _).mp hrep
    exact SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep
      ((SimpleGraph.hasOrthogonalRep_def _ _).mpr
        ⟨fun u ↦ f u.1, fun u ↦ hf0 u.1, fun u v huv ↦ hforth u.1 v.1 huv⟩)
  · let k := (newmanRayGraph d).orthogonalRank
    obtain ⟨f, hf0, hforth⟩ :=
      (SimpleGraph.hasOrthogonalRep_def _ _).mp (newmanRayGraph d).hasOrthogonalRep_orthogonalRank
    let toRay : NewmanEvenState d → NewmanRayState d := fun u ↦
      if h : u.1 0 = false then ⟨u.1, h, u.2⟩
      else ⟨antipode u.1, by cases hu0 : u.1 0 <;> simp [antipode, hu0] at h ⊢,
        (even_negCount_antipode_iff h4 u.1).mpr u.2⟩
    have hadj_toRay : ∀ u v : NewmanEvenState d,
        (newmanEvenGraph d).Adj u v → (newmanRayGraph d).Adj (toRay u) (toRay v) := by
      intro u v huv
      dsimp only [toRay]
      split_ifs with hu hv hv
      · exact huv
      · exact (orthogonalityGraph_adj_antipode_right hd u.1 v.1).mpr huv
      · exact (orthogonalityGraph_adj_antipode_left hd u.1 v.1).mpr huv
      · exact (orthogonalityGraph_adj_antipode_left hd u.1 (antipode v.1)).mpr
          ((orthogonalityGraph_adj_antipode_right hd u.1 v.1).mpr huv)
    have hrep : (newmanEvenGraph d).HasOrthogonalRep k :=
      (SimpleGraph.hasOrthogonalRep_def _ _).mpr
        ⟨fun u ↦ f (toRay u), fun u ↦ hf0 (toRay u),
          fun u v huv ↦ hforth (toRay u) (toRay v) (hadj_toRay u v huv)⟩
    calc d = (newmanEvenGraph d).orthogonalRank := (orthogonalRank_newmanEvenGraph hd h4).symm
      _ ≤ k := SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep hrep

end StructuralRelations

/-! ### 4. Diameter and Non-Isolation of Newman Graphs -/

section DiameterAndNonIsolation

private lemma exists_common_neighbor_even {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d)
    (x y : NewmanEvenState d) :
    ∃ z : NewmanEvenState d, (newmanEvenGraph d).Adj x z ∧ (newmanEvenGraph d).Adj y z := by
  let A : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ x.1 i = y.1 i
  let B : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ x.1 i ≠ y.1 i
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
  have hunionAB : A ∪ B = Finset.univ := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact eq_or_ne (x.1 i) (y.1 i)
  have hcardAB : A.card + B.card = d := by
    rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, Finset.card_univ, Fintype.card_fin]
  have hB_even : Even B.card := (even_hammingDist_iff x.1 y.1).mpr ⟨fun _ ↦ y.2, fun _ ↦ x.2⟩
  rcases h4 with ⟨k, rfl⟩
  rcases hB_even with ⟨b, hb⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, A.card = a + a := ⟨2 * k - b, by omega⟩
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (by omega : a ≤ A.card)
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (by omega : b ≤ B.card)
  have hdisj' : Disjoint A' B' := hdisjAB.mono hA'sub hB'sub
  let zvec : Fin (4 * k) → Bool := fun i ↦ if i ∈ A' ∪ B' then !(x.1 i) else x.1 i
  have hxz : hammingDist x.1 zvec = 2 * k := by
    have hfilt : (Finset.univ.filter fun i : Fin (4 * k) ↦ x.1 i ≠ zvec i) = A' ∪ B' := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zvec]
      by_cases hi : i ∈ A' ∪ B' <;> simp [hi]
    change (Finset.univ.filter fun i : Fin (4 * k) ↦ x.1 i ≠ zvec i).card = 2 * k
    rw [hfilt, Finset.card_union_of_disjoint hdisj', hA'card, hB'card]; omega
  have hyz : hammingDist y.1 zvec = 2 * k := by
    have hfilt : (Finset.univ.filter fun i : Fin (4 * k) ↦ y.1 i ≠ zvec i) = A' ∪ (B \ B') := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, zvec]
      by_cases hxy : x.1 i = y.1 i
      · have hiB : i ∉ B := fun h ↦ (Finset.mem_filter.mp h).2 hxy
        have hiB' : i ∉ B' := fun h ↦ hiB (hB'sub h)
        by_cases hiA' : i ∈ A' <;> simp [hxy, hiB, hiB', hiA']
      · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxy⟩
        have hiA' : i ∉ A' := fun h ↦ hxy (Finset.mem_filter.mp (hA'sub h)).2
        have hyn : y.1 i = !(x.1 i) := by
          cases hx : x.1 i <;> cases hy : y.1 i <;> simp [hx, hy] at hxy ⊢
        by_cases hiB' : i ∈ B' <;> simp [hiB, hiA', hiB', hyn]
    have hdisj2 : Disjoint A' (B \ B') := hdisjAB.mono hA'sub Finset.sdiff_subset
    change (Finset.univ.filter fun i : Fin (4 * k) ↦ y.1 i ≠ zvec i).card = 2 * k
    rw [hfilt, Finset.card_union_of_disjoint hdisj2, Finset.card_sdiff_of_subset hB'sub,
      hA'card, hB'card]
    omega
  have hz_even : Even (negSet zvec).card := by
    have hiff := even_hammingDist_iff x.1 zvec
    rw [hxz] at hiff
    exact (hiff.mp ⟨k, by omega⟩).mp x.2
  refine ⟨⟨zvec, hz_even⟩, ?_, ?_⟩
  · rw [newmanEvenGraph_adj_iff_orthogonalityGraph, SimpleGraph.orthogonalityGraph_adj]
    exact ⟨fun h ↦ by rw [h, hammingDist_self] at hxz; omega, by dsimp only; omega⟩
  · rw [newmanEvenGraph_adj_iff_orthogonalityGraph, SimpleGraph.orthogonalityGraph_adj]
    exact ⟨fun h ↦ by rw [h, hammingDist_self] at hyz; omega, by dsimp only; omega⟩

private lemma exists_common_neighbor_ray {d : ℕ} [NeZero d] (h4 : 4 ∣ d)
    (x y : NewmanRayState d) :
    ∃ z : NewmanRayState d, (newmanRayGraph d).Adj x z ∧ (newmanRayGraph d).Adj y z := by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨z, hxz, hyz⟩ := exists_common_neighbor_even hd h4 ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
  cases hz0 : z.1 0
  · exact ⟨⟨z.1, hz0, z.2⟩, hxz, hyz⟩
  · exact ⟨⟨antipode z.1, by simp [antipode, hz0], (even_negCount_antipode_iff h4 z.1).mpr z.2⟩,
      (orthogonalityGraph_adj_antipode_right hd x.1 z.1).mpr hxz,
      (orthogonalityGraph_adj_antipode_right hd y.1 z.1).mpr hyz⟩

private lemma ediam_and_diam_eq_two_of_nonadj {V : Type*} {G : SimpleGraph V}
    (hle : G.ediam ≤ 2) {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    G.ediam = 2 ∧ G.diam = 2 := by
  have h2 : (2 : ℕ∞) ≤ G.edist x y := by
    by_contra hlt; push Not at hlt
    rw [← one_add_one_eq_two] at hlt
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp
        ((ENat.lt_add_one_iff ENat.one_ne_top).mp hlt) with hadj | heq
    · exact hnadj hadj
    · exact hxy heq
  have hed : G.ediam = 2 := le_antisymm hle (h2.trans G.edist_le_ediam)
  have hcast := G.natCast_diam_eq_ediam_iff.mpr (by rw [hed]; simp)
  rw [hed] at hcast
  exact ⟨hed, by exact_mod_cast hcast⟩

/-- For every positive multiple `d` of `4`, `newmanEvenGraph d` has no isolated vertices. -/
theorem not_isIsolated_newmanEvenGraph {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d)
    (x : NewmanEvenState d) : ¬ (newmanEvenGraph d).IsIsolated x := fun hiso ↦ by
  obtain ⟨z, hxz, _⟩ := exists_common_neighbor_even hd h4 x x
  exact hiso z hxz

/-- For every positive multiple `d` of `4`, `newmanRayGraph d` has no isolated vertices. -/
theorem not_isIsolated_newmanRayGraph {d : ℕ} [NeZero d] (h4 : 4 ∣ d) (x : NewmanRayState d) :
    ¬ (newmanRayGraph d).IsIsolated x := fun hiso ↦ by
  obtain ⟨z, hxz, _⟩ := exists_common_neighbor_ray h4 x x
  exact hiso z hxz

/-- For every positive multiple `d` of `4`, `newmanEvenGraph d` has extended diameter at most `2`.
-/
theorem lemma2_ediam_newmanEvenGraph_le_two {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (newmanEvenGraph d).ediam ≤ 2 :=
  SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
    obtain ⟨z, hxz, hyz⟩ := exists_common_neighbor_even hd h4 x y
    exact ((newmanEvenGraph d).edist_le (.cons hxz (.cons hyz.symm .nil))).trans (by norm_num)

/-- For every positive multiple `d` of `4`, `newmanEvenGraph d` has exact extended diameter `2`
and diameter `2`. -/
theorem lemma2_diam_newmanEvenGraph {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (newmanEvenGraph d).ediam = 2 ∧ (newmanEvenGraph d).diam = 2 := by
  let x : NewmanEvenState d := ⟨fun _ ↦ false, by simp⟩
  let y : NewmanEvenState d :=
    ⟨fun _ ↦ true, by rcases h4 with ⟨k, rfl⟩; exact ⟨2 * k, by simp; omega⟩⟩
  refine ediam_and_diam_eq_two_of_nonadj (lemma2_ediam_newmanEvenGraph_le_two hd h4) (x := x)
    (y := y) (fun h ↦ by have h0 := congrFun (congrArg Subtype.val h) ⟨0, hd⟩; simp [x, y] at h0) ?_
  rw [newmanEvenGraph_adj]
  rintro ⟨_, hdist⟩
  have hhd : hammingDist x.1 y.1 = d := by simp [hammingDist, x, y]
  omega

/-- For every positive multiple `d` of `4`, `newmanRayGraph d` has extended diameter at most `2`.
-/
theorem lemma2_ediam_newmanRayGraph_le_two {d : ℕ} [NeZero d] (h4 : 4 ∣ d) :
    (newmanRayGraph d).ediam ≤ 2 :=
  SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
    obtain ⟨z, hxz, hyz⟩ := exists_common_neighbor_ray h4 x y
    exact ((newmanRayGraph d).edist_le (.cons hxz (.cons hyz.symm .nil))).trans (by norm_num)

/-- At `d = 4`, the ray-normalized Newman graph is the complete graph on `4` vertices. -/
theorem newmanRayGraph_four_eq_top : newmanRayGraph 4 = ⊤ := by
  ext x y
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  rw [newmanRayGraph_adj]
  have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  have hpos : 0 < hammingDist x.1 y.1 := hammingDist_pos.mpr hne'
  have hle3 : hammingDist x.1 y.1 ≤ 3 := by
    have hsub : (Finset.univ.filter fun i : Fin 4 ↦ x.1 i ≠ y.1 i) ⊆ Finset.univ.erase 0 := by
      intro i hi; rw [Finset.mem_erase]
      refine ⟨fun hi0 ↦ ?_, Finset.mem_univ i⟩
      subst hi0; exact (Finset.mem_filter.mp hi).2 (x.2.1.trans y.2.1.symm)
    exact (Finset.card_le_card hsub).trans (by decide)
  rcases (even_hammingDist_iff x.1 y.1).mpr ⟨fun _ ↦ y.2.2, fun _ ↦ x.2.2⟩ with ⟨r, hr⟩
  exact ⟨hne, by omega⟩

/-- For every multiple `d > 4` of `4`, `newmanRayGraph d` has exact extended diameter `2` and
diameter `2`. -/
theorem lemma2_diam_newmanRayGraph {d : ℕ} [NeZero d] (h4 : 4 ∣ d) (hd : 4 < d) :
    (newmanRayGraph d).ediam = 2 ∧ (newmanRayGraph d).diam = 2 := by
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have hi₁₂ : i₁ ≠ i₂ := by intro h; simp [i₁, i₂] at h
  let x : NewmanRayState d := ⟨fun _ ↦ false, rfl, by simp⟩
  let yvec : Fin d → Bool := fun i ↦ decide (i = i₁ ∨ i = i₂)
  have hy0 : yvec 0 = false := by
    have h01 : (0 : Fin d) ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this
    have h02 : (0 : Fin d) ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₂] at this
    simp [yvec, h01, h02]
  have hycard : (Finset.univ.filter fun i : Fin d ↦ yvec i = true).card = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ yvec i = true) = {i₁, i₂} := by
      ext i; simp [yvec]
    rw [hfilt, Finset.card_pair hi₁₂]
  let y : NewmanRayState d := ⟨yvec, hy0, ⟨1, by omega⟩⟩
  refine ediam_and_diam_eq_two_of_nonadj (lemma2_ediam_newmanRayGraph_le_two h4) (x := x) (y := y)
    (fun h ↦ by have h1 := congrFun (congrArg Subtype.val h) i₁; simp [x, y, yvec] at h1) ?_
  rw [newmanRayGraph_adj]
  rintro ⟨_, hdist⟩
  have hhd : hammingDist x.1 y.1 = 2 := by
    have hfeq : (Finset.univ.filter fun i : Fin d ↦ x.1 i ≠ y.1 i) =
        (Finset.univ.filter fun i : Fin d ↦ yvec i = true) := by ext i; simp [x, y]
    change (Finset.univ.filter fun i : Fin d ↦ x.1 i ≠ y.1 i).card = 2
    rw [hfeq, hycard]
  omega

end DiameterAndNonIsolation

/-! ### 5. Exponential Scaling, Amplification, and Verified `d = 4` Discrepancy -/

section ExponentialScaling

private lemma indepNum_pos_of_nonempty {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.indepNum := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
  have h1 : 1 ≤ G.indepNum := by simpa using hind.card_le_indepNum
  omega

/-- Exponential upper bound on the independence number of `newmanRayGraph d`:
$\alpha(\mathtt{Y}_d) \le (199 / 100)^d / 4$. -/
theorem indepNum_newmanRayGraph_le {d : ℕ} [NeZero d] (h4 : 4 ∣ d) :
    ((newmanRayGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d / 4 := by
  have h4eq : (4 : ℝ) * ((newmanRayGraph d).indepNum : ℝ) =
      ((SimpleGraph.orthogonalityGraph d).indepNum : ℝ) := by
    exact_mod_cast indepNum_newmanRayGraph h4
  linarith [SimpleGraph.indepNum_orthogonalityGraph_le_pow (NeZero.pos d) h4]

/-- Exponential lower bound on the fractional chromatic number of `newmanRayGraph d`:
$(200 / 199)^d \le \chi_f(\mathtt{Y}_d)$. -/
theorem fractionalChromaticNumber_newmanRayGraph_ge {d : ℕ} [NeZero d] (h4 : 4 ∣ d) :
    (200 / 199 : ℝ) ^ d ≤ (newmanRayGraph d).fractionalChromaticNumber := by
  have hd : 0 < d := NeZero.pos d
  have hd2 : 2 ≤ d := by rcases h4 with ⟨k, rfl⟩; omega
  have hα_pos : (0 : ℝ) < ((newmanRayGraph d).indepNum : ℝ) := by
    exact_mod_cast indepNum_pos_of_nonempty (newmanRayGraph d)
  have hcard : (Fintype.card (NewmanRayState d) : ℝ) = (2 : ℝ) ^ (d - 2) := by
    exact_mod_cast card_newmanRayState hd2
  have hpow : (2 : ℝ) ^ (d - 2) * 4 = (2 : ℝ) ^ d := by
    calc (2 : ℝ) ^ (d - 2) * 4 = (2 : ℝ) ^ (d - 2) * (2 : ℝ) ^ 2 := by norm_num
      _ = (2 : ℝ) ^ (d - 2 + 2) := (pow_add 2 (d - 2) 2).symm
      _ = (2 : ℝ) ^ d := by congr 1; omega
  calc (200 / 199 : ℝ) ^ d = (2 : ℝ) ^ d / (199 / 100 : ℝ) ^ d := by rw [← div_pow]; norm_num
    _ = (2 : ℝ) ^ (d - 2) / ((199 / 100 : ℝ) ^ d / 4) := by rw [div_div_eq_mul_div, hpow]
    _ ≤ (Fintype.card (NewmanRayState d) : ℝ) / ((newmanRayGraph d).indepNum : ℝ) := by
        rw [hcard]; exact div_le_div_of_nonneg_left (by positivity) hα_pos
          (indepNum_newmanRayGraph_le h4)
    _ ≤ (newmanRayGraph d).fractionalChromaticNumber :=
        card_div_indepNum_le_fractionalChromaticNumber_aux (newmanRayGraph d)

/-- Exponential lower bound on the chromatic number of `newmanRayGraph d`:
$(200 / 199)^d \le \chi(\mathtt{Y}_d)$. -/
theorem chromaticNumber_newmanRayGraph_ge {d : ℕ} [NeZero d] (h4 : 4 ∣ d) :
    (200 / 199 : ℝ) ^ d ≤ ((newmanRayGraph d).chromaticNumber.toNat : ℝ) :=
  (fractionalChromaticNumber_newmanRayGraph_ge h4).trans
    (fractionalChromaticNumber_le_chromaticNumber_aux (newmanRayGraph d))

/-- Exponential upper bound on the independence number of `newmanEvenGraph d`:
$\alpha(\mathtt{Y}^{\mathrm{even}}_d) \le (199 / 100)^d / 2$. -/
theorem indepNum_newmanEvenGraph_le {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    ((newmanEvenGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d / 2 := by
  have h2eq : (2 : ℝ) * ((newmanEvenGraph d).indepNum : ℝ) =
      ((SimpleGraph.orthogonalityGraph d).indepNum : ℝ) := by
    exact_mod_cast indepNum_newmanEvenGraph hd h4
  linarith [SimpleGraph.indepNum_orthogonalityGraph_le_pow hd h4]

/-- Exponential lower bound on the fractional chromatic number of `newmanEvenGraph d`:
$(200 / 199)^d \le \chi_f(\mathtt{Y}^{\mathrm{even}}_d)$. -/
theorem fractionalChromaticNumber_newmanEvenGraph_ge {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (200 / 199 : ℝ) ^ d ≤ (newmanEvenGraph d).fractionalChromaticNumber := by
  have hα_pos : (0 : ℝ) < ((newmanEvenGraph d).indepNum : ℝ) := by
    exact_mod_cast indepNum_pos_of_nonempty (newmanEvenGraph d)
  have hcard : (Fintype.card (NewmanEvenState d) : ℝ) = (2 : ℝ) ^ (d - 1) := by
    exact_mod_cast card_newmanEvenState (by omega)
  have hpow : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
    calc (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ 1 := by norm_num
      _ = (2 : ℝ) ^ (d - 1 + 1) := (pow_add 2 (d - 1) 1).symm
      _ = (2 : ℝ) ^ d := by congr 1; omega
  calc (200 / 199 : ℝ) ^ d = (2 : ℝ) ^ d / (199 / 100 : ℝ) ^ d := by rw [← div_pow]; norm_num
    _ = (2 : ℝ) ^ (d - 1) / ((199 / 100 : ℝ) ^ d / 2) := by rw [div_div_eq_mul_div, hpow]
    _ ≤ (Fintype.card (NewmanEvenState d) : ℝ) / ((newmanEvenGraph d).indepNum : ℝ) := by
        rw [hcard]; exact div_le_div_of_nonneg_left (by positivity) hα_pos
          (indepNum_newmanEvenGraph_le hd h4)
    _ ≤ (newmanEvenGraph d).fractionalChromaticNumber :=
        card_div_indepNum_le_fractionalChromaticNumber_aux (newmanEvenGraph d)

/-- Exponential lower bound on the chromatic number of `newmanEvenGraph d`:
$(200 / 199)^d \le \chi(\mathtt{Y}^{\mathrm{even}}_d)$. -/
theorem chromaticNumber_newmanEvenGraph_ge {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (200 / 199 : ℝ) ^ d ≤ ((newmanEvenGraph d).chromaticNumber.toNat : ℝ) :=
  (fractionalChromaticNumber_newmanEvenGraph_ge hd h4).trans
    (fractionalChromaticNumber_le_chromaticNumber_aux (newmanEvenGraph d))

/-- Exponential quantum advantage for any SNFC channel realizing `newmanRayGraph d` ($d = 4k$,
$k \ge 1$): alphabet size $2^{d-2}$, complete confusability graph, zero single-shot zero-error
capacity, zero unassisted conclusive identification index, full conclusive identification with
$d$-dimensional quantum assistance, and $\mathtt{QA}(N) \ge \frac{1}{d}(200 / 199)^d$. -/
theorem theo9_newmanRayGraph_exponential_advantage {d : ℕ} [NeZero d] (h4 : 4 ∣ d)
    {N : DiscreteChannel (NewmanRayState d) (NewmanRayState d)}
    (hN : IsSNFC N) (hsupp : supportGraph N = newmanRayGraph d) :
    Fintype.card (NewmanRayState d) = 2 ^ (d - 2) ∧
      (confusabilityGraph N = ⊤ ∧ singleShotZeroErrorCap N = 0) ∧
      ciUnassisted N = 0 ∧
      ciQuantumAssisted ⟨N, hN⟩ d = 2 ^ (d - 2) ∧
      ((newmanRayGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d / 4 ∧
      (200 / 199 : ℝ) ^ d ≤ ((newmanRayGraph d).chromaticNumber.toNat : ℝ) ∧
      (1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d ≤ quantumAdvantageRatio N := by
  have hd : 0 < d := NeZero.pos d
  have hcard : Fintype.card (NewmanRayState d) = 2 ^ (d - 2) :=
    card_newmanRayState (by rcases h4 with ⟨k, rfl⟩; omega)
  have htop : confusabilityGraph N = ⊤ :=
    (prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr
      (hsupp ▸ lemma2_ediam_newmanRayGraph_le_two h4)
  have hciq : ciQuantumAssisted ⟨N, hN⟩ d = 2 ^ (d - 2) := by
    have h := theo4_ciQuantumAssisted_orthogonalRank hN
    rwa [hsupp, orthogonalRank_newmanRayGraph h4, hcard] at h
  have hχ := chromaticNumber_newmanRayGraph_ge h4
  have hqa : (1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d ≤ quantumAdvantageRatio N := by
    rw [quantumAdvantageRatio_def, hsupp, orthogonalRank_newmanRayGraph h4, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hχ (Nat.cast_nonneg d)
  exact ⟨hcard, ⟨htop, (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr htop⟩,
    (ciUnassisted_eq_zero_iff_no_isolated hN).mpr (hsupp ▸ not_isIsolated_newmanRayGraph h4),
    hciq, indepNum_newmanRayGraph_le h4, hχ, hqa⟩

/-- Exponential quantum advantage for any SNFC channel realizing `newmanEvenGraph d` ($d = 4k$,
$k \ge 1$): alphabet size $2^{d-1}$, complete confusability graph, zero single-shot zero-error
capacity, zero unassisted conclusive identification index, full conclusive identification with
$d$-dimensional quantum assistance, and $\mathtt{QA}(N) \ge \frac{1}{d}(200 / 199)^d$. -/
theorem theo9_newmanEvenGraph_exponential_advantage {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d)
    {N : DiscreteChannel (NewmanEvenState d) (NewmanEvenState d)}
    (hN : IsSNFC N) (hsupp : supportGraph N = newmanEvenGraph d) :
    Fintype.card (NewmanEvenState d) = 2 ^ (d - 1) ∧
      (confusabilityGraph N = ⊤ ∧ singleShotZeroErrorCap N = 0) ∧
      ciUnassisted N = 0 ∧
      ciQuantumAssisted ⟨N, hN⟩ d = 2 ^ (d - 1) ∧
      ((newmanEvenGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d / 2 ∧
      (200 / 199 : ℝ) ^ d ≤ ((newmanEvenGraph d).chromaticNumber.toNat : ℝ) ∧
      (1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d ≤ quantumAdvantageRatio N := by
  have hcard : Fintype.card (NewmanEvenState d) = 2 ^ (d - 1) := card_newmanEvenState (by omega)
  have htop : confusabilityGraph N = ⊤ :=
    (prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN).mpr
      (hsupp ▸ lemma2_ediam_newmanEvenGraph_le_two hd h4)
  have hciq : ciQuantumAssisted ⟨N, hN⟩ d = 2 ^ (d - 1) := by
    have h := theo4_ciQuantumAssisted_orthogonalRank hN
    rwa [hsupp, orthogonalRank_newmanEvenGraph hd h4, hcard] at h
  have hχ := chromaticNumber_newmanEvenGraph_ge hd h4
  have hqa : (1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d ≤ quantumAdvantageRatio N := by
    rw [quantumAdvantageRatio_def, hsupp, orthogonalRank_newmanEvenGraph hd h4, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hχ (Nat.cast_nonneg d)
  exact ⟨hcard, ⟨htop, (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr htop⟩,
    (ciUnassisted_eq_zero_iff_no_isolated hN).mpr (hsupp ▸ not_isIsolated_newmanEvenGraph hd h4),
    hciq, indepNum_newmanEvenGraph_le hd h4, hχ, hqa⟩

/-- Co-normal product amplification of any Newman channel whose dimension `d` satisfies
`1 < (1 / d) * (200 / 199) ^ d`: its $m$-fold co-normal product channels preserve $c_\circ = 0$
and $\mathrm{ci}_\circ = 0$, amplify $\mathtt{QA}$ by at least $((1 / d) (200 / 199)^d)^m$, and
diverge to $+\infty$ as $m \to \infty$. -/
theorem theo8_newmanRayGraph_amplification {d : ℕ} [NeZero d] (h4 : 4 ∣ d)
    (hgt : 1 < (1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d)
    {N : DiscreteChannel (NewmanRayState d) (NewmanRayState d)}
    (hN : IsSNFC N) (hsupp : supportGraph N = newmanRayGraph d) :
    (∀ m : ℕ, 1 ≤ m →
      confusabilityGraph (coNormalPowChannel N m) = ⊤ ∧
        singleShotZeroErrorCap (coNormalPowChannel N m) = 0 ∧
        ciUnassisted (coNormalPowChannel N m) = 0 ∧
        ((1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d) ^ m ≤
          quantumAdvantageRatio (coNormalPowChannel N m)) ∧
    Filter.Tendsto (fun m : ℕ ↦ quantumAdvantageRatio (coNormalPowChannel N m))
      Filter.atTop Filter.atTop := by
  have hdiam : (supportGraph N).ediam ≤ 2 := hsupp ▸ lemma2_ediam_newmanRayGraph_le_two h4
  have hci : ciUnassisted N = 0 :=
    (ciUnassisted_eq_zero_iff_no_isolated hN).mpr (hsupp ▸ not_isIsolated_newmanRayGraph h4)
  have hratio_ge : (1 / (d : ℝ)) * (200 / 199 : ℝ) ^ d ≤
      (supportGraph N).fractionalChromaticNumber / ((supportGraph N).orthogonalRank : ℝ) := by
    rw [hsupp, orthogonalRank_newmanRayGraph h4, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (fractionalChromaticNumber_newmanRayGraph_ge h4)
      (Nat.cast_nonneg d)
  have hgap : 1 < (supportGraph N).fractionalChromaticNumber /
      ((supportGraph N).orthogonalRank : ℝ) := lt_of_lt_of_le hgt hratio_ge
  refine ⟨fun m hm ↦ ?_, (theo8_quantumAdvantageRatio_unbounded hN hdiam hci hgap).2.1⟩
  have h := theo8_coNormalPow_channel hN hdiam hci hgap hm
    (isSNFC_coNormalPowChannel N m) (supportGraph_coNormalPowChannel N m)
  exact ⟨h.1.1, h.1.2, h.2.1, (pow_le_pow_left₀ (by positivity) hratio_ge m).trans h.2.2.1⟩

/-- Concrete non-vacuity witness instantiating the co-normal scaling and Newman exponential
advantage theorems at `d = 1600`: the canonical SNFC channel on `newmanRayGraph 1600` satisfies
`1 < (1 / 1600) * (200 / 199) ^ 1600`, so its $m$-fold co-normal product channels drive
$\mathtt{QA}$ to $+\infty$. -/
theorem newmanRayGraph_1600_amplification_witness :
    let N := snfcOfGraph (newmanRayGraph 1600)
    1 < (1 / (1600 : ℝ)) * (200 / 199 : ℝ) ^ 1600 ∧
      Filter.Tendsto (fun m : ℕ ↦ quantumAdvantageRatio (coNormalPowChannel N m))
        Filter.atTop Filter.atTop := by
  have h25 : (113 / 100 : ℝ) ≤ (200 / 199 : ℝ) ^ 25 := by norm_num
  have h100 : (8 / 5 : ℝ) ≤ (200 / 199 : ℝ) ^ 100 := by
    calc (8 / 5 : ℝ) ≤ (113 / 100 : ℝ) ^ 4 := by norm_num
      _ ≤ ((200 / 199 : ℝ) ^ 25) ^ 4 := pow_le_pow_left₀ (by positivity) h25 4
      _ = (200 / 199 : ℝ) ^ 100 := by rw [← pow_mul]
  have h1600 : (1600 : ℝ) < (200 / 199 : ℝ) ^ 1600 := by
    calc (1600 : ℝ) < (8 / 5 : ℝ) ^ 16 := by norm_num
      _ ≤ ((200 / 199 : ℝ) ^ 100) ^ 16 := pow_le_pow_left₀ (by positivity) h100 16
      _ = (200 / 199 : ℝ) ^ 1600 := by rw [← pow_mul]
  have hgt : 1 < (1 / (1600 : ℝ)) * (200 / 199 : ℝ) ^ 1600 := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1600), one_mul]
    exact h1600
  exact ⟨hgt, (theo8_newmanRayGraph_amplification (d := 1600) (by norm_num) hgt
    (isSNFC_snfcOfGraph _) (supportGraph_snfcOfGraph _)).2⟩

/-- Exact $d = 4$ discrepancy between the literal even-parity Newman graph (`|V| = 8`, `α = 2`,
`diam = 2`) and the antipodally ray-normalized Newman graph (`|V| = 4 = 2^(4-2)`, `α = 1`,
`diam = 1`). -/
theorem newman_even_vs_ray_counterexample_four :
    Fintype.card (NewmanEvenState 4) = 8 ∧
      Fintype.card (NewmanEvenState 4) ≠ 2 ^ (4 - 2) ∧
      (newmanEvenGraph 4).indepNum = 2 ∧
      (newmanRayGraph 4).indepNum = 1 ∧
      Fintype.card (NewmanRayState 4) = 4 ∧
      (newmanRayGraph 4).diam = 1 ∧
      (newmanEvenGraph 4).diam = 2 := by
  have hcard_even : Fintype.card (NewmanEvenState 4) = 8 := by
    simpa using card_newmanEvenState (d := 4) (by norm_num)
  have hcard_ray : Fintype.card (NewmanRayState 4) = 4 := by
    simpa using card_newmanRayState (d := 4) (by norm_num)
  have hind_even : (newmanEvenGraph 4).indepNum = 2 := by
    have h := indepNum_newmanEvenGraph (d := 4) (by norm_num) (by norm_num)
    rw [SimpleGraph.indepNum_orthogonalityGraph_four] at h; omega
  have hind_ray : (newmanRayGraph 4).indepNum = 1 := by
    have h := indepNum_newmanRayGraph (d := 4) (by norm_num)
    rw [SimpleGraph.indepNum_orthogonalityGraph_four] at h; omega
  have hdiam_ray : (newmanRayGraph 4).diam = 1 := by
    have hle : (newmanRayGraph 4).ediam ≤ 1 := SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
      rcases eq_or_ne u v with rfl | hne
      · simp
      · have hadj : (newmanRayGraph 4).Adj u v := by rw [newmanRayGraph_four_eq_top]; exact hne
        exact (newmanRayGraph 4).edist_le (.cons hadj .nil)
    have hge : (1 : ℕ∞) ≤ (newmanRayGraph 4).ediam := by
      have : Nontrivial (NewmanRayState 4) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne (NewmanRayState 4)
      have h1 : (newmanRayGraph 4).edist u v = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (by rw [newmanRayGraph_four_eq_top]; exact huv)
      exact h1 ▸ (newmanRayGraph 4).edist_le_ediam
    have hed : (newmanRayGraph 4).ediam = 1 := le_antisymm hle hge
    have hcast := (newmanRayGraph 4).natCast_diam_eq_ediam_iff.mpr (by rw [hed]; simp)
    rw [hed] at hcast
    exact_mod_cast hcast
  exact ⟨hcard_even, by omega, hind_even, hind_ray, hcard_ray, hdiam_ray,
    (lemma2_diam_newmanEvenGraph (d := 4) (by norm_num) (by norm_num)).2⟩

end ExponentialScaling

end Papers.arxiv_2604_00089
