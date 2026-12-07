module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "The Capacity of the
   Relay Channel", arXiv:2609.15709 (v2), https://arxiv.org/abs/2609.15709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import Papers.arxiv_2609_15709.RelayChannel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Relay Information Measures, Feasibility Sets, and Single-Letter Rate Bounds

Base-2 conditional entropy and mutual information on finite probability mass functions, pure-`PMF`
bridges to `InformationTheory.channelMutualInfo`, repaired uncoordinated and coordinated
compress-forward feasibility (`IndFeasible`, `CorFeasible`), Cover–El Gamal compress-forward
(`coverElGamalCFRate`), uncoordinated (`uncoordinatedCFRate`), coordinated (`coordinatedCFRate`),
decode-forward (`decodeForwardRate`), and cut-set (`cutSetBound`) rate characterizations, and the
counterexample to literal eq. (109).

## Main declarations

- `Papers.arxiv_2609_15709.pmfCondMutualInfo`,
  `Papers.arxiv_2609_15709.pmfPairMutualInfo`, `Papers.arxiv_2609_15709.pmfCondEntropy`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_eq_sub`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_prod_right`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_prod_left`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_comp_right_le`,
  `Papers.arxiv_2609_15709.toReal_pmf_map_apply`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_eq_zero_of_indep`.
- `Papers.arxiv_2609_15709.pmfPairMutualInfo_eq_channelMutualInfo`,
  `Papers.arxiv_2609_15709.pmfCondMutualInfo_eq_sum_channelMutualInfo`.
- `Papers.arxiv_2609_15709.exists_indFeasibleLiteral_not_independent`.
- `Papers.arxiv_2609_15709.IndFeasible`, `Papers.arxiv_2609_15709.CorFeasible`,
  `Papers.arxiv_2609_15709.cfJointPMF_eq_forJointPMF_of_isCorScheme`,
  `Papers.arxiv_2609_15709.isCorScheme_entropy_eq`,
  `Papers.arxiv_2609_15709.corFeasible_iff_entropy_ge`,
  `Papers.arxiv_2609_15709.exists_cfScheme_reindex`,
  `Papers.arxiv_2609_15709.uncoordinatedCFRate_eq_sSup_card`,
  `Papers.arxiv_2609_15709.coordinatedCFRate_eq_sSup_card`,
  `Papers.arxiv_2609_15709.CEGScheme`, `Papers.arxiv_2609_15709.cegJointPMF`,
  `Papers.arxiv_2609_15709.CEGFeasible`, `Papers.arxiv_2609_15709.uncoordinatedCFRate`,
  `Papers.arxiv_2609_15709.coordinatedCFRate`,
  `Papers.arxiv_2609_15709.coverElGamalCFRate`, `Papers.arxiv_2609_15709.relayJointPMF`,
  `Papers.arxiv_2609_15709.decodeForwardRate`, `Papers.arxiv_2609_15709.cutSetBound`.
- `Papers.arxiv_2609_15709.decodeForwardRate_le_cutSetBound`,
  `Papers.arxiv_2609_15709.uncoordinatedCFRate_le_coverElGamalCFRate`,
  `Papers.arxiv_2609_15709.coordinatedCFRate_le_coverElGamalCFRate`.

## Source correspondence

Formalizes Section 4 (`\label{feasibilityset1}` through `\label{RDF}`, eqs. (81)–(126)) of
`arXiv:2609.15709v2` (`mainresult.tex`).

## Formalization notes

- In `mainresult.tex` eq. (109), membership in
  `\mathcal{P}_{\mathrm{cor}}` is required in place of `\mathcal{P}_{\mathrm{ind}}`; any scheme in
  `\mathcal{P}_{\mathrm{cor}}` has `p_{\mathrm{cf}}(\cdot | \hat{y}_r, x_r)` independent of
  `\hat{y}_r`, forcing `I_{\mathrm{cf}}(\hat{Y}_r ; Y_r | X_r) = 0`, whereas
  `exists_indFeasibleLiteral_not_independent` exhibits an independent scheme with strictly positive
  `I_{\mathrm{cf}}(\hat{Y}_r ; Y_r | X_r)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory Real Set

/-! ### Base-2 conditional entropy and mutual information on finite PMFs -/

section PMFInformationMeasures

/-- Base-2 conditional mutual information `I(U ; V | Z)` (in bits) under finite joint PMF
`p : PMF Ω`. -/
abbrev pmfCondMutualInfo {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) : ℝ :=
  condMutualInfoRVBits p U V Z

/-- Definitional unfolding of `pmfCondMutualInfo`. -/
lemma pmfCondMutualInfo_def {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) :
    pmfCondMutualInfo p U V Z = condMutualInfoRVBits p U V Z := rfl

/-- Nonnegativity of `pmfCondMutualInfo`. -/
theorem pmfCondMutualInfo_nonneg {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) : 0 ≤ pmfCondMutualInfo p U V Z :=
  condMutualInfoRVBits_nonneg p U V Z

/-- Symmetry of `pmfCondMutualInfo` in its first two arguments. -/
theorem pmfCondMutualInfo_comm {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) :
    pmfCondMutualInfo p U V Z = pmfCondMutualInfo p V U Z :=
  condMutualInfoRVBits_comm p U V Z

/-- Base-2 unconditional mutual information `I(U ; V)` (in bits) under finite joint PMF
`p : PMF Ω`. -/
abbrev pmfPairMutualInfo {Ω A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) : ℝ :=
  pmfCondMutualInfo p U V (fun _ ↦ ())

/-- Definitional unfolding of `pmfPairMutualInfo`. -/
lemma pmfPairMutualInfo_def {Ω A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) :
    pmfPairMutualInfo p U V = pmfCondMutualInfo p U V (fun _ ↦ ()) := rfl

/-- Nonnegativity of `pmfPairMutualInfo`. -/
theorem pmfPairMutualInfo_nonneg {Ω A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) : 0 ≤ pmfPairMutualInfo p U V :=
  pmfCondMutualInfo_nonneg p U V _

/-- Symmetry of `pmfPairMutualInfo`. -/
theorem pmfPairMutualInfo_comm {Ω A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) :
    pmfPairMutualInfo p U V = pmfPairMutualInfo p V U :=
  pmfCondMutualInfo_comm p U V _

/-- Base-2 conditional entropy `H(U | Z)` (in bits) under finite joint PMF `p : PMF Ω`. -/
abbrev pmfCondEntropy {Ω A C : Type*} [Fintype A] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (Z : Ω → C) : ℝ :=
  condEntropyRVBits p U Z

/-- Definitional unfolding of `pmfCondEntropy`. -/
lemma pmfCondEntropy_def {Ω A C : Type*} [Fintype A] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (Z : Ω → C) :
    pmfCondEntropy p U Z = condEntropyRVBits p U Z := rfl

/-- Nonnegativity of `pmfCondEntropy`. -/
theorem pmfCondEntropy_nonneg {Ω A C : Type*} [Fintype A] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (Z : Ω → C) : 0 ≤ pmfCondEntropy p U Z :=
  condEntropyRVBits_nonneg p U Z

/-- Entropy-difference formula `pmfCondMutualInfo p U V Z = pmfCondEntropy p U Z -
pmfCondEntropy p U (fun ω ↦ (V ω, Z ω))`. -/
theorem pmfCondMutualInfo_eq_sub {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) :
    pmfCondMutualInfo p U V Z =
      pmfCondEntropy p U Z - pmfCondEntropy p U (fun ω ↦ (V ω, Z ω)) :=
  condMutualInfoRVBits_eq_cond_sub p U V Z

/-- Conditioning on an additional random variable cannot increase `pmfCondEntropy`. -/
theorem pmfCondEntropy_prod_right_le {Ω A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) :
    pmfCondEntropy p U (fun ω ↦ (V ω, Z ω)) ≤ pmfCondEntropy p U Z :=
  condEntropyRVBits_prod_right_le p U V Z

/-- Pushforward invariance of `pmfCondEntropy`. -/
theorem pmfCondEntropy_map {Ω Ω' A C : Type*}
    [Fintype A] [Fintype C]
    (p : PMF Ω) (φ : Ω → Ω') (U : Ω' → A) (Z : Ω' → C) :
    pmfCondEntropy (p.map φ) U Z = pmfCondEntropy p (U ∘ φ) (Z ∘ φ) := by
  simp_rw [pmfCondEntropy_def, condEntropyRVBits_def]
  rw [PMF.map_comp]
  rfl

/-- Pushforward invariance of `pmfCondMutualInfo`. -/
theorem pmfCondMutualInfo_map {Ω Ω' A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (φ : Ω → Ω') (U : Ω' → A) (V : Ω' → B) (Z : Ω' → C) :
    pmfCondMutualInfo (p.map φ) U V Z = pmfCondMutualInfo p (U ∘ φ) (V ∘ φ) (Z ∘ φ) := by
  rw [pmfCondMutualInfo_eq_sub, pmfCondMutualInfo_eq_sub, pmfCondEntropy_map, pmfCondEntropy_map]
  rfl

/-- Chain rule for `pmfCondMutualInfo`: `I(U ; (V, W) | Z) = I(U ; V | Z) + I(U ; W | (V, Z))`. -/
theorem pmfCondMutualInfo_prod_right {Ω A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (W : Ω → C) (Z : Ω → D) :
    pmfCondMutualInfo p U (fun ω ↦ (V ω, W ω)) Z =
      pmfCondMutualInfo p U V Z + pmfCondMutualInfo p U W (fun ω ↦ (V ω, Z ω)) := by
  rw [pmfCondMutualInfo_eq_sub, pmfCondMutualInfo_eq_sub, pmfCondMutualInfo_eq_sub]
  let e : (B × C) × D ≃ C × (B × D) :=
    ⟨fun x ↦ (x.1.2, (x.1.1, x.2)), fun x ↦ ((x.2.1, x.1), x.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 : pmfCondEntropy p U (fun ω ↦ ((V ω, W ω), Z ω)) =
      pmfCondEntropy p U (fun ω ↦ (W ω, (V ω, Z ω))) :=
    (condEntropyRVBits_comp_equiv_right p e U (fun ω ↦ ((V ω, W ω), Z ω))).symm
  rw [h1]
  ring

/-- Left chain rule for `pmfCondMutualInfo`:
`I((U, W) ; V | Z) = I(U ; V | Z) + I(W ; V | (U, Z))`. -/
theorem pmfCondMutualInfo_prod_left {Ω A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : PMF Ω) (U : Ω → A) (W : Ω → B) (V : Ω → C) (Z : Ω → D) :
    pmfCondMutualInfo p (fun ω ↦ (U ω, W ω)) V Z =
      pmfCondMutualInfo p U V Z + pmfCondMutualInfo p W V (fun ω ↦ (U ω, Z ω)) := by
  rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_prod_right, pmfCondMutualInfo_comm p V U,
    pmfCondMutualInfo_comm p V W]

/-- Right chain rule for `pmfPairMutualInfo`:
`I(U ; (V, W)) = I(U ; V) + I(U ; W | V)`. -/
theorem pmfPairMutualInfo_prod_right {Ω A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (W : Ω → C) :
    pmfPairMutualInfo p U (fun ω ↦ (V ω, W ω)) =
      pmfPairMutualInfo p U V + pmfCondMutualInfo p U W V := by
  rw [pmfPairMutualInfo_def, pmfPairMutualInfo_def, pmfCondMutualInfo_prod_right]
  congr 1
  exact condMutualInfoRVBits_comp_equiv_right p (Equiv.prodPUnit B).symm U W V

/-- Left chain rule for `pmfPairMutualInfo`:
`I((U, W) ; V) = I(U ; V) + I(W ; V | U)`. -/
theorem pmfPairMutualInfo_prod_left {Ω A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (W : Ω → B) (V : Ω → C) :
    pmfPairMutualInfo p (fun ω ↦ (U ω, W ω)) V =
      pmfPairMutualInfo p U V + pmfCondMutualInfo p W V U := by
  rw [pmfPairMutualInfo_comm, pmfPairMutualInfo_prod_right, pmfPairMutualInfo_comm p V U,
    pmfCondMutualInfo_comm p V W]

/-- Conditional data-processing inequality `pmfCondMutualInfo p U (f ∘ V) Z ≤
pmfCondMutualInfo p U V Z`. -/
theorem pmfCondMutualInfo_comp_right_le {Ω A B B' C : Type*}
    [Fintype A] [Fintype B] [Fintype B'] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (f : B → B') (Z : Ω → C) :
    pmfCondMutualInfo p U (f ∘ V) Z ≤ pmfCondMutualInfo p U V Z := by
  rw [pmfCondMutualInfo_eq_sub, pmfCondMutualInfo_eq_sub]
  exact sub_le_sub_left
    (condEntropyRVBits_le_comp_right p U (fun ω ↦ (V ω, Z ω)) (Prod.map f id)) _

/-- Left conditional data-processing inequality `pmfCondMutualInfo p (f ∘ U) V Z ≤
pmfCondMutualInfo p U V Z`. -/
theorem pmfCondMutualInfo_comp_left_le {Ω A A' B C : Type*}
    [Fintype A] [Fintype A'] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (f : A → A') (V : Ω → B) (Z : Ω → C) :
    pmfCondMutualInfo p (f ∘ U) V Z ≤ pmfCondMutualInfo p U V Z := by
  rw [pmfCondMutualInfo_comm p (f ∘ U) V Z, pmfCondMutualInfo_comm p U V Z]
  exact pmfCondMutualInfo_comp_right_le p V U f Z

/-- Pointwise `.toReal` evaluation of a pushforward `PMF` over a finite domain. -/
theorem toReal_pmf_map_apply {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : PMF Ω) (f : Ω → α) (a : α) :
    (p.map f a).toReal = ∑ ω : Ω, if f ω = a then (p ω).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : f ω = a
  · simp [h]
  · simp [h, Ne.symm h]

/-- Vanishing of `pmfCondMutualInfo` under conditional factorization. -/
theorem pmfCondMutualInfo_eq_zero_of_indep {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C)
    (hind : ∀ a b c,
      (∑ ω : Ω, if U ω = a ∧ V ω = b ∧ Z ω = c then (p ω).toReal else 0) *
      (∑ ω : Ω, if Z ω = c then (p ω).toReal else 0) =
      (∑ ω : Ω, if U ω = a ∧ Z ω = c then (p ω).toReal else 0) *
      (∑ ω : Ω, if V ω = b ∧ Z ω = c then (p ω).toReal else 0)) :
    pmfCondMutualInfo p U V Z = 0 := by
  rw [pmfCondMutualInfo_def, condMutualInfoRVBits_eq_zero_iff]
  intro a b c
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_pmf_map_apply, toReal_pmf_map_apply,
    toReal_pmf_map_apply, toReal_pmf_map_apply]
  simpa only [Prod.mk.injEq] using hind a b c

/-- Conditional entropy upper bound by `Real.logb 2 (Fintype.card A)`. -/
theorem pmfCondEntropy_le_logb_card {Ω A C : Type*}
    [Fintype A] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (Z : Ω → C) :
    pmfCondEntropy p U Z ≤ Real.logb 2 (Fintype.card A) :=
  (condEntropyRVBits_le_entropyRVBits p U Z).trans (entropyRVBits_le_logb_card p U)

/-- Conditional entropy `pmfCondEntropy p U Z` is at most `pmfCondEntropy p U (fun _ ↦ ())`. -/
theorem pmfCondEntropy_le_pair {Ω A C : Type*} [Fintype A] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (Z : Ω → C) :
    pmfCondEntropy p U Z ≤ pmfCondEntropy p U (fun _ : Ω ↦ ()) :=
  (condEntropyRVBits_le_entropyRVBits p U Z).trans_eq (condEntropyRVBits_unit_right p U).symm

/-- Pure-`PMF` bridge: if the joint distribution of `(U, V)` under `p` equals
`channelJointPMF q W`, then `pmfPairMutualInfo p U V = channelMutualInfo q W`. -/
theorem pmfPairMutualInfo_eq_channelMutualInfo {Ω A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (q : PMF A) (W : DiscreteChannel A B)
    (hjoint : p.map (fun ω ↦ (U ω, V ω)) = channelJointPMF q W) :
    pmfPairMutualInfo p U V = channelMutualInfo q W := by
  rw [pmfPairMutualInfo_def, pmfCondMutualInfo_def, condMutualInfoRVBits_of_subsingleton_cond,
    entropyRVBits_def, entropyRVBits_def, entropyRVBits_def]
  have hU : p.map U = q := by
    rw [show U = Prod.fst ∘ (fun ω ↦ (U ω, V ω)) from rfl, ← PMF.map_comp, hjoint,
      map_fst_channelJointPMF]
  have hV : p.map V = channelOutputPMF q W := by
    rw [show V = Prod.snd ∘ (fun ω ↦ (U ω, V ω)) from rfl, ← PMF.map_comp, hjoint,
      map_snd_channelJointPMF]
  rw [hU, hV, hjoint, pmfShannonEntropyReal_channelJointPMF, channelMutualInfo_def]
  ring

private lemma negMulLog_mul_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.negMulLog (u * v) = u * Real.negMulLog v + Real.negMulLog u * v := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp
    · simp only [Real.negMulLog_def, Real.log_mul hu_pos.ne' hv_pos.ne']
      ring

private lemma toReal_map_triple_fst_thd {Ω A B C : Type*}
    [Finite Ω] [Finite A] [Fintype B] [Finite C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) (a : A) (c : C) :
    (p.map (fun ω ↦ (U ω, Z ω)) (a, c)).toReal =
      ∑ b : B, (p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c)).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite C
  have hpmf : p.map (fun ω ↦ (U ω, Z ω)) (a, c) =
      ∑ b : B, p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c) := by
    simp_rw [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : U ω = a ∧ Z ω = c
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (V ω)]
      · simp
      · intro b _ hb
        split_ifs with heq
        · exact False.elim (hb (Prod.mk.inj (Prod.mk.inj heq).2).1)
        · rfl
      · intro hv; exact False.elim (hv (Finset.mem_univ _))
    · split_ifs with h1
      · exact False.elim (h ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩)
      · symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with h2
        · exact False.elim (h ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj (Prod.mk.inj h2).2).2.symm⟩)
        · rfl
  rw [hpmf, ENNReal.toReal_sum fun b _ ↦ PMF.apply_ne_top _ _]

private lemma toReal_map_triple_snd_thd {Ω A B C : Type*}
    [Finite Ω] [Fintype A] [Finite B] [Finite C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) (b : B) (c : C) :
    (p.map (fun ω ↦ (V ω, Z ω)) (b, c)).toReal =
      ∑ a : A, (p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c)).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  have hpmf : p.map (fun ω ↦ (V ω, Z ω)) (b, c) =
      ∑ a : A, p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c) := by
    simp_rw [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : V ω = b ∧ Z ω = c
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (U ω)]
      · simp
      · intro a _ ha
        split_ifs with heq
        · exact False.elim (ha (Prod.mk.inj heq).1)
        · rfl
      · intro hu; exact False.elim (hu (Finset.mem_univ _))
    · split_ifs with h1
      · exact False.elim (h ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩)
      · symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with h2
        · exact False.elim (h ⟨(Prod.mk.inj (Prod.mk.inj h2).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj h2).2).2.symm⟩)
        · rfl
  rw [hpmf, ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top _ _]

private lemma toReal_map_triple_thd {Ω A B C : Type*}
    [Finite Ω] [Fintype A] [Fintype B] [Finite C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) (c : C) :
    (p.map Z c).toReal =
      ∑ a : A, ∑ b : B, (p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c)).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ := Fintype.ofFinite C
  have hpmf : p.map Z c = ∑ a : A, ∑ b : B, p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c) := by
    simp_rw [PMF.map_apply, tsum_fintype]
    conv_rhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : Z ω = c
    · subst h
      rw [Finset.sum_eq_single (U ω)]
      · rw [Finset.sum_eq_single (V ω)]
        · simp
        · intro b _ hb
          split_ifs with heq
          · exact False.elim (hb (Prod.mk.inj (Prod.mk.inj heq).2).1)
          · rfl
        · intro hv; exact False.elim (hv (Finset.mem_univ _))
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with heq
        · exact False.elim (ha (Prod.mk.inj heq).1)
        · rfl
      · intro hu; exact False.elim (hu (Finset.mem_univ _))
    · split_ifs with h1
      · exact False.elim (h h1.symm)
      · symm
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with h2
        · exact False.elim (h (Prod.mk.inj (Prod.mk.inj h2).2).2.symm)
        · rfl
  rw [hpmf, ENNReal.toReal_sum fun a _ ↦ ENNReal.sum_ne_top.mpr fun b _ ↦ PMF.apply_ne_top _ _]
  refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_sum fun b _ ↦ PMF.apply_ne_top _ _

/-- Pure-`PMF` conditional mutual information bridge: if `(U, V, Z)` factors as
`uZ(c) * q(c)(a) * W(c)(a, b)`, then `pmfCondMutualInfo p U V Z` equals the `uZ`-weighted average
of `channelMutualInfo (q c) (W c)`. -/
theorem pmfCondMutualInfo_eq_sum_channelMutualInfo {Ω A B C : Type*}
    [Finite Ω] [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C)
    (uZ : PMF C) (q : C → PMF A) (W : C → DiscreteChannel A B)
    (hjoint : ∀ a b c, (p.map (fun ω ↦ (U ω, V ω, Z ω))) (a, b, c) = uZ c * q c a * W c a b) :
    pmfCondMutualInfo p U V Z =
      ∑ c : C, (uZ c).toReal * channelMutualInfo (q c) (W c) := by
  have hmi_eq : pmfCondMutualInfo p U V Z =
      (pmfShannonEntropyReal (p.map (fun ω ↦ (U ω, Z ω))) +
        pmfShannonEntropyReal (p.map (fun ω ↦ (V ω, Z ω))) -
        pmfShannonEntropyReal (p.map (fun ω ↦ ((U ω, V ω), Z ω))) -
        pmfShannonEntropyReal (p.map Z)) / Real.log 2 := by
    rw [pmfCondMutualInfo_def, condMutualInfoRVBits_def]
    have h1 := entropyRVBits_prod_eq_right p U Z
    have h2 := entropyRVBits_prod_eq_right p V Z
    have h3 := entropyRVBits_prod_eq_right p (fun ω ↦ (U ω, V ω)) Z
    simp only [entropyRVBits_def] at h1 h2 h3
    rw [sub_div, sub_div, add_div]
    linarith
  rw [hmi_eq]
  have htri : ∀ (a : A) (b : B) (c : C),
      (p.map (fun ω ↦ (U ω, V ω, Z ω)) (a, b, c)).toReal =
        (uZ c).toReal * (q c a).toReal * (W c a b).toReal := fun a b c ↦ by
    rw [hjoint a b c, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have huz : ∀ (a : A) (c : C),
      (p.map (fun ω ↦ (U ω, Z ω)) (a, c)).toReal = (uZ c).toReal * (q c a).toReal := fun a c ↦ by
    rw [toReal_map_triple_fst_thd p U V Z a c]
    simp_rw [htri, ← Finset.mul_sum, (W c a).sum_toReal_eq_one, mul_one]
  have hvz : ∀ (b : B) (c : C),
      (p.map (fun ω ↦ (V ω, Z ω)) (b, c)).toReal =
        (uZ c).toReal * (channelOutputPMF (q c) (W c) b).toReal := fun b c ↦ by
    rw [toReal_map_triple_snd_thd p U V Z b c, toReal_channelOutputPMF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [htri]; ring
  have hz : ∀ c : C, (p.map Z c).toReal = (uZ c).toReal := fun c ↦ by
    rw [toReal_map_triple_thd p U V Z c]
    have hW : ∀ a : A, ∑ b : B, (W c a b).toReal = 1 := fun a ↦ (W c a).sum_toReal_eq_one
    simp_rw [htri, ← Finset.mul_sum, hW, mul_one]
    rw [← Finset.mul_sum, (q c).sum_toReal_eq_one, mul_one]
  have hHUZ : pmfShannonEntropyReal (p.map (fun ω ↦ (U ω, Z ω))) =
      (∑ c : C, (uZ c).toReal * pmfShannonEntropyReal (q c)) + pmfShannonEntropyReal uZ := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ c : C,
        (∑ a : A, Real.negMulLog ((p.map (fun ω ↦ (U ω, Z ω))) (a, c)).toReal) =
          (uZ c).toReal * pmfShannonEntropyReal (q c) + Real.negMulLog (uZ c).toReal := fun c ↦ by
      simp_rw [huz, negMulLog_mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        Finset.sum_add_distrib, ← Finset.mul_sum, (q c).sum_toReal_eq_one,
        mul_one, pmfShannonEntropyReal_def]
    simp_rw [hrow, Finset.sum_add_distrib, pmfShannonEntropyReal_def]
  have hHVZ : pmfShannonEntropyReal (p.map (fun ω ↦ (V ω, Z ω))) =
      (∑ c : C, (uZ c).toReal * pmfShannonEntropyReal (channelOutputPMF (q c) (W c))) +
        pmfShannonEntropyReal uZ := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ c : C,
        (∑ b : B, Real.negMulLog ((p.map (fun ω ↦ (V ω, Z ω))) (b, c)).toReal) =
          (uZ c).toReal * pmfShannonEntropyReal (channelOutputPMF (q c) (W c)) +
            Real.negMulLog (uZ c).toReal := fun c ↦ by
      simp_rw [hvz, negMulLog_mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        Finset.sum_add_distrib, ← Finset.mul_sum,
        (channelOutputPMF (q c) (W c)).sum_toReal_eq_one, mul_one, pmfShannonEntropyReal_def]
    simp_rw [hrow, Finset.sum_add_distrib, pmfShannonEntropyReal_def]
  have hHUVZ : pmfShannonEntropyReal (p.map (fun ω ↦ ((U ω, V ω), Z ω))) =
      (∑ c : C, (uZ c).toReal *
        (pmfShannonEntropyReal (q c) + ∑ a : A, (q c a).toReal * pmfShannonEntropyReal (W c a))) +
        pmfShannonEntropyReal uZ := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ c : C,
        (∑ ab : A × B, Real.negMulLog ((p.map (fun ω ↦ ((U ω, V ω), Z ω))) (ab, c)).toReal) =
          (uZ c).toReal *
            (pmfShannonEntropyReal (q c) +
              ∑ a : A, (q c a).toReal * pmfShannonEntropyReal (W c a)) +
            Real.negMulLog (uZ c).toReal := fun c ↦ by
      rw [Fintype.sum_prod_type]
      have hab : ∀ (a : A) (b : B),
          Real.negMulLog ((p.map (fun ω ↦ ((U ω, V ω), Z ω))) ((a, b), c)).toReal =
            (uZ c).toReal * ((q c a).toReal * Real.negMulLog (W c a b).toReal +
              Real.negMulLog (q c a).toReal * (W c a b).toReal) +
            Real.negMulLog (uZ c).toReal * ((q c a).toReal * (W c a b).toReal) := fun a b ↦ by
        have heq : (p.map (fun ω ↦ ((U ω, V ω), Z ω))) ((a, b), c) =
            (p.map (fun ω ↦ (U ω, V ω, Z ω))) (a, b, c) := by
          rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases h1 : a = U ω ∧ b = V ω ∧ c = Z ω
          · rcases h1 with ⟨rfl, rfl, rfl⟩
            simp
          · have ha1 : ((a, b), c) ≠ ((U ω, V ω), Z ω) := fun h ↦ by
              rcases Prod.mk.inj h with ⟨h', rfl⟩
              rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
              exact h1 ⟨rfl, rfl, rfl⟩
            have ha2 : (a, b, c) ≠ (U ω, V ω, Z ω) := fun h ↦ by
              rcases Prod.mk.inj h with ⟨rfl, h'⟩
              rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
              exact h1 ⟨rfl, rfl, rfl⟩
            simp [ha1, ha2]
        rw [heq, htri, mul_assoc ((uZ c).toReal),
          negMulLog_mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          negMulLog_mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      simp_rw [hab, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW : ∀ a : A, ∑ b : B, (W c a b).toReal = 1 := fun a ↦ (W c a).sum_toReal_eq_one
      have h1 : (∑ a : A, ∑ b : B, ((q c a).toReal * Real.negMulLog (W c a b).toReal +
          Real.negMulLog (q c a).toReal * (W c a b).toReal)) =
          pmfShannonEntropyReal (q c) +
            ∑ a : A, (q c a).toReal * pmfShannonEntropyReal (W c a) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW, mul_one,
          pmfShannonEntropyReal_def, add_comm]
      have h2 : (∑ a : A, (q c a).toReal * ∑ b : B, (W c a b).toReal) = 1 := by
        simp_rw [hW, mul_one, (q c).sum_toReal_eq_one]
      rw [h1, h2, mul_one]
    simp_rw [hrow, Finset.sum_add_distrib, pmfShannonEntropyReal_def]
  have hHZ : pmfShannonEntropyReal (p.map Z) = pmfShannonEntropyReal uZ := by
    simp_rw [pmfShannonEntropyReal_def, hz]
  rw [hHUZ, hHVZ, hHUVZ, hHZ]
  have hdiff :
      ((∑ c : C, (uZ c).toReal * pmfShannonEntropyReal (q c)) + pmfShannonEntropyReal uZ +
        ((∑ c : C, (uZ c).toReal * pmfShannonEntropyReal (channelOutputPMF (q c) (W c))) +
          pmfShannonEntropyReal uZ) -
        ((∑ c : C, (uZ c).toReal *
          (pmfShannonEntropyReal (q c) + ∑ a : A, (q c a).toReal * pmfShannonEntropyReal (W c a))) +
          pmfShannonEntropyReal uZ) -
        pmfShannonEntropyReal uZ) =
      ∑ c : C, (uZ c).toReal *
        (pmfShannonEntropyReal (channelOutputPMF (q c) (W c)) -
          ∑ a : A, (q c a).toReal * pmfShannonEntropyReal (W c a)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have halg : ∀ (x y z t : ℝ),
        (x + t + (y + t) - (x + z + t) - t) = y - z := fun x y z t ↦ by ring
    rw [halg _ _ _ (pmfShannonEntropyReal uZ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hdiff, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [channelMutualInfo_def, mul_div_assoc]

end PMFInformationMeasures

/-! ### Compress-forward feasibility, single-letter rates, and eq. (109) counterexample -/

section CompressForwardRates

variable {X_s X_r Y_r Y_d Y_hat : Type*}

/-- **Counterexample (eq. 109)**: under the literal membership condition
`P ∈ \mathcal{P}_{\mathrm{cor}}` in `mainresult.tex` eq. (109), any member `P` has
`p_{\mathrm{cf}}(\cdot | \hat{y}_r, x_r)` independent of `\hat{y}_r`, so
`I_{\mathrm{cf}}(\hat{Y}_r ; Y_r | X_r) = 0`, whereas there exists an independent scheme with
strictly positive `I_{\mathrm{cf}}(\hat{Y}_r ; Y_r | X_r)`. -/
theorem exists_indFeasibleLiteral_not_independent :
    ∃ (W : DiscreteRelayChannel Bool Bool Bool Bool) (P : CFScheme Bool Bool Bool Bool),
      IsIndScheme P ∧ ¬ IsCorScheme W P ∧
        0 < pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
          (fun z ↦ z.2.1) := by
  let W : DiscreteRelayChannel Bool Bool Bool Bool := fun _ _ ↦ PMF.uniformFintype (Bool × Bool)
  let rev : Bool → Bool → PMF Bool := fun yhat _ ↦ PMF.pure yhat
  let P : CFScheme Bool Bool Bool Bool :=
    { inputPMF := PMF.uniformFintype (Bool × Bool)
      revComp := rev
      compPrior := fun _ ↦ PMF.uniformFintype Bool }
  refine ⟨W, P, ?_, ?_, ?_⟩
  · rw [isIndScheme_def]
    ext ⟨xs, xr⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp only [Fintype.sum_bool, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      ENNReal.toReal_mul]
    cases xs <;> cases xr <;>
      simp [P, PMF.uniformFintype_apply, ENNReal.toReal_add] <;> norm_num
  · intro hcor
    have h0 := hcor true true (by simp [P])
    have h1 := congrArg (fun q : PMF Bool ↦ (q true).toReal) h0
    have hxr : (∑ xs : Bool, (P.inputPMF (xs, true)).toReal) = 1 / 2 := by
      simp [P, PMF.uniformFintype_apply]
      norm_num
    have hxr_ne : (∑ xs : Bool, (P.inputPMF (xs, true)).toReal) ≠ 0 := by rw [hxr]; norm_num
    rw [relayMarginalRelayChannel_apply W P true hxr_ne true] at h1
    simp [P, rev, W, PMF.uniformFintype_apply] at h1
    norm_num at h1
  · rw [pmfCondMutualInfo_def]
    by_contra hle
    have h0 : condMutualInfoRVBits (cfJointPMF W P)
        (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) = 0 :=
      le_antisymm (not_lt.mp hle) (condMutualInfoRVBits_nonneg _ _ _ _)
    rw [condMutualInfoRVBits_eq_zero_iff] at h0
    have hbayes : ∀ xr yr yh : Bool,
        bayesPosterior (P.compPrior xr) (fun u ↦ P.revComp u xr) yr yh =
          if yh = yr then 1 else 0 := fun xr yr yh ↦ by
      have hden : (∑ u : Bool, (P.compPrior xr u).toReal *
          (P.revComp u xr yr).toReal) = 1 / 2 := by
        cases yr <;> simp [P, rev, PMF.uniformFintype_apply]
      have hden_ne : (∑ u : Bool, (P.compPrior xr u).toReal *
          (P.revComp u xr yr).toReal) ≠ 0 := by rw [hden]; norm_num
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by split_ifs <;> simp)).mp
      rw [toReal_bayesPosterior_apply _ _ _ hden_ne yh, hden]
      cases yh <;> cases yr <;> simp [P, rev, PMF.uniformFintype_apply]
    have hcf_val : ∀ z : Bool × Bool × Bool × Bool × Bool,
        (cfJointPMF W P z).toReal = if z.2.2.1 = z.2.2.2.1 then 1 / 16 else 0 :=
      fun ⟨xs, xr, yh, yr, yd⟩ ↦ by
        rw [cfJointPMF_apply, hbayes xr yr yh, ENNReal.toReal_mul, ENNReal.toReal_mul]
        cases yh <;> cases yr <;>
          simp [P, W, PMF.uniformFintype_apply] <;> norm_num
    have habc := congrArg ENNReal.toReal (h0 true true true)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_pmf_map_apply, toReal_pmf_map_apply,
      toReal_pmf_map_apply, toReal_pmf_map_apply] at habc
    simp [Fintype.sum_prod_type, hcf_val] at habc

/-- Feasible uncoordinated compress-forward schemes `\mathcal{P}_{\mathrm{ind-feasible}}`
(repaired to require `IsIndScheme P`, `H_{\mathrm{cf}}(Y_r | X_r) ≥ H_{\mathrm{for}}(Y_r | X_r)`,
and `I_{\mathrm{cf}}(\hat{Y}_r ; Y_r | X_r) < I_{\mathrm{cf}}(X_r ; Y_d)`). -/
def IndFeasible [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) : Prop :=
  IsIndScheme P ∧
    pmfCondEntropy (forJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ≤
      pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ∧
    pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
      pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2)

/-- Definitional unfolding of `IndFeasible`. -/
lemma indFeasible_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    IndFeasible W P = (IsIndScheme P ∧
      pmfCondEntropy (forJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ≤
        pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ∧
      pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
        pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2)) := rfl

/-- Feasible coordinated compress-forward schemes `\mathcal{P}_{\mathrm{cor-feasible}}`
(repaired to require `IsCorScheme W P` and
`I_{\mathrm{for}}(\hat{Y}_r ; Y_r | X_r) < I_{\mathrm{for}}(\hat{Y}_r, X_r ; Y_d)`). -/
def CorFeasible [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) : Prop :=
  IsCorScheme W P ∧
    pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
      pmfPairMutualInfo (forJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2)

/-- Definitional unfolding of `CorFeasible`. -/
lemma corFeasible_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    CorFeasible W P = (IsCorScheme W P ∧
      pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
        pmfPairMutualInfo (forJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2)) := rfl

/-- For every correlated scheme `P` (`IsCorScheme W P`), the Bayes-repaired reverse-compression
joint distribution `cfJointPMF W P` coincides identically with `forJointPMF W P`
(`mainresult.tex:103,111`). -/
theorem cfJointPMF_eq_forJointPMF_of_isCorScheme {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (hcor : IsCorScheme W P) :
    cfJointPMF W P = forJointPMF W P := by
  ext ⟨xs, xr, yh, yr, yd⟩
  rw [cfJointPMF_apply, forJointPMF_apply]
  by_cases hxr0 : (∑ xs' : X_s, (P.inputPMF (xs', xr)).toReal) = 0
  · have hxs0 : P.inputPMF (xs, xr) = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
        hxr0 xs (Finset.mem_univ xs)
      by_contra hne
      exact (ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩) h0
    simp [hxs0]
  · by_cases hq0 : (relayMarginalRelayChannel W P xr yr).toReal = 0
    · have hnum0 : (∑ xs' : X_s, ∑ yd' : Y_d,
          (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr, yd')).toReal) /
          (∑ xs' : X_s, (P.inputPMF (xs', xr)).toReal) = 0 :=
        (relayMarginalRelayChannel_apply W P xr hxr0 yr).symm.trans hq0
      have hnum_zero : (∑ xs' : X_s, ∑ yd' : Y_d,
          (P.inputPMF (xs', xr)).toReal * (W xs' xr (yr, yd')).toReal) = 0 :=
        (div_eq_zero_iff.mp hnum0).resolve_right hxr0
      have hterm0 : ∑ yd' : Y_d,
          (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd')).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity).mp hnum_zero xs (Finset.mem_univ xs)
      have hpair0 : (P.inputPMF (xs, xr)).toReal * (W xs xr (yr, yd)).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hterm0 yd
          (Finset.mem_univ yd)
      have hmul0 : P.inputPMF (xs, xr) * W xs xr (yr, yd) = 0 := by
        rcases mul_eq_zero.mp hpair0 with h1 | h2
        · have hx0 : P.inputPMF (xs, xr) = 0 := by
            by_contra hne
            exact (ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩) h1
          simp [hx0]
        · have hw0 : W xs xr (yr, yd) = 0 := by
            by_contra hne
            exact (ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩) h2
          simp [hw0]
      simp [hmul0]
    · have hterm_eq : ∀ u : Y_hat,
          (P.compPrior xr u).toReal * (P.revComp u xr yr).toReal =
          (P.compPrior xr u).toReal * (relayMarginalRelayChannel W P xr yr).toReal := fun u ↦ by
        by_cases hu : P.compPrior xr u = 0
        · simp [hu]
        · rw [hcor xr u hu]
      have hden_for : (∑ u : Y_hat, (P.compPrior xr u).toReal *
          (relayMarginalRelayChannel W P xr yr).toReal) =
          (relayMarginalRelayChannel W P xr yr).toReal := by
        rw [← Finset.sum_mul, (P.compPrior xr).sum_toReal_eq_one, one_mul]
      have hden_cf : (∑ u : Y_hat, (P.compPrior xr u).toReal *
          (P.revComp u xr yr).toReal) =
          (relayMarginalRelayChannel W P xr yr).toReal := by
        simp_rw [hterm_eq]; exact hden_for
      have hden_cf_ne : (∑ u : Y_hat, (P.compPrior xr u).toReal *
          (P.revComp u xr yr).toReal) ≠ 0 := by
        rw [hden_cf]; exact hq0
      have hden_for_ne : (∑ u : Y_hat, (P.compPrior xr u).toReal *
          (relayMarginalRelayChannel W P xr yr).toReal) ≠ 0 := by
        rw [hden_for]; exact hq0
      have hpost : bayesPosterior (P.compPrior xr) (fun u ↦ P.revComp u xr) yr yh =
          bayesPosterior (P.compPrior xr) (fun _ ↦ relayMarginalRelayChannel W P xr)
            yr yh := by
        apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)).mp
        rw [toReal_bayesPosterior_apply _ _ _ hden_cf_ne yh,
          toReal_bayesPosterior_apply _ _ _ hden_for_ne yh, hden_cf, hden_for,
          hterm_eq yh]
      rw [hpost]

/-- Every correlated scheme `P` (`IsCorScheme W P`) satisfies the entropy-covering condition
`H_{\mathrm{for}}(Y_r | X_r) = H_{\mathrm{cf}}(Y_r | X_r)` (`mainresult.tex` eqs. (83), (111)). -/
theorem isCorScheme_entropy_eq {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (hcor : IsCorScheme W P) :
    pmfCondEntropy (forJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) =
      pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) := by
  rw [cfJointPMF_eq_forJointPMF_of_isCorScheme W P hcor]

/-- Including `H_{\mathrm{for}}(Y_r | X_r) ≤ H_{\mathrm{cf}}(Y_r | X_r)` (`mainresult.tex`
eq. (83)) in `CorFeasible` yields an equivalent predicate (`mainresult.tex:111`). -/
theorem corFeasible_iff_entropy_ge {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat) :
    CorFeasible W P ↔
      IsCorScheme W P ∧
        pmfCondEntropy (forJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ≤
          pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ∧
        pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
          (fun z ↦ z.2.1) <
          pmfPairMutualInfo (forJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1))
            (fun z ↦ z.2.2.2.2) :=
  ⟨fun ⟨hcor, hmi⟩ ↦ ⟨hcor, (isCorScheme_entropy_eq W P hcor).le, hmi⟩,
    fun ⟨hcor, _, hmi⟩ ↦ ⟨hcor, hmi⟩⟩

/-- General Cover–El Gamal compress-forward scheme `(p(x_s, x_r), p(\hat{y}_r | y_r, x_r))` with
arbitrary joint input distribution and arbitrary finite compression alphabet `Y_hat`. -/
@[ext]
structure CEGScheme (X_s X_r Y_r Y_hat : Type*) where
  /-- Joint input distribution `p(x_s, x_r)`. -/
  inputPMF : PMF (X_s × X_r)
  /-- Forward compression channel `p(\hat{y}_r | y_r, x_r)`. -/
  fwdComp : Y_r → X_r → PMF Y_hat

/-- Induced 5-tuple joint PMF `(X_s, X_r, Y_hat, Y_r, Y_d)` of a `CEGScheme`. -/
def cegJointPMF (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (Q : CEGScheme X_s X_r Y_r Y_hat) :
    PMF (X_s × X_r × Y_hat × Y_r × Y_d) :=
  Q.inputPMF.bind fun ⟨xs, xr⟩ ↦
    (W xs xr).bind fun ⟨yr, yd⟩ ↦
      (Q.fwdComp yr xr).map fun yhat ↦ (xs, xr, yhat, yr, yd)

/-- Pointwise evaluation of `cegJointPMF`. -/
@[simp, grind =]
theorem cegJointPMF_apply (W : DiscreteRelayChannel X_s X_r Y_r Y_d)
    (Q : CEGScheme X_s X_r Y_r Y_hat)
    (xs : X_s) (xr : X_r) (yhat : Y_hat) (yr : Y_r) (yd : Y_d) :
    cegJointPMF W Q (xs, xr, yhat, yr, yd) =
      Q.inputPMF (xs, xr) * W xs xr (yr, yd) * Q.fwdComp yr xr yhat := by
  classical
  rw [cegJointPMF, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · rw [PMF.bind_apply, tsum_eq_single (yr, yd)]
    · rw [PMF.map_apply, tsum_eq_single yhat]
      · simp [mul_assoc]
      · intro yh' hyh'; simp [hyh'.symm]
    · rintro ⟨yr', yd'⟩ hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      rintro yh'
      simp only [ite_eq_right_iff, Prod.mk.injEq]
      rintro ⟨_, _, _, rfl, rfl⟩
      exact False.elim (hy' rfl)
  · rintro ⟨xs', xr'⟩ hx'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro ⟨yr', yd'⟩
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro yh'
    simp only [ite_eq_right_iff, Prod.mk.injEq]
    rintro ⟨rfl, rfl, _, _, _⟩
    exact False.elim (hx' rfl)

/-- Cover–El Gamal compress-forward feasibility condition
`I(\hat{Y}_r ; Y_r | X_r) \le I(\hat{Y}_r, X_r ; Y_d)`. -/
def CEGFeasible [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (Q : CEGScheme X_s X_r Y_r Y_hat) : Prop :=
  pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ≤
    pmfPairMutualInfo (cegJointPMF W Q) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2)

/-- Definitional unfolding of `CEGFeasible`. -/
lemma cegFeasible_def [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (Q : CEGScheme X_s X_r Y_r Y_hat) :
    CEGFeasible W Q =
      (pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
        (fun z ↦ z.2.1) ≤
      pmfPairMutualInfo (cegJointPMF W Q) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2)) := rfl

/-- Uncoordinated compress-forward rate `R_{\mathrm{U-CF}}` (`\label{uncoordinatedcompressforward}`,
eq. (114)), taking `sSup` over feasible independent schemes with `|Y_hat| = |X_r|`. -/
def uncoordinatedCFRate [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Nonempty Y_r] [Nonempty X_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : ℝ :=
  sSup {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, IndFeasible W P ∧
    r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}

/-- Definitional unfolding of `uncoordinatedCFRate`. -/
lemma uncoordinatedCFRate_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Nonempty Y_r] [Nonempty X_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    uncoordinatedCFRate W =
      sSup {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, IndFeasible W P ∧
        r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
          (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)} := rfl

/-- Coordinated compress-forward rate `R_{\mathrm{C-CF}}` (`\label{coordinatedcompressforward}`,
eq. (119)), taking `sSup` over feasible correlated schemes with `|Y_hat| = |X_r|`. -/
def coordinatedCFRate [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Nonempty Y_r] [Nonempty X_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : ℝ :=
  sSup {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, CorFeasible W P ∧
    r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}

/-- Definitional unfolding of `coordinatedCFRate`. -/
lemma coordinatedCFRate_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Nonempty Y_r] [Nonempty X_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    coordinatedCFRate W =
      sSup {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, CorFeasible W P ∧
        r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
          (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)} := rfl

/-- Full Cover–El Gamal compress-forward rate `R_{\mathrm{CF-CEG}}` with unrestricted finite
auxiliary alphabet `Y_hat`. -/
def coverElGamalCFRate [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : ℝ :=
  sSup {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
    (Q : CEGScheme X_s X_r Y_r Y_hat), CEGFeasible W Q ∧
      r = pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}

/-- Definitional unfolding of `coverElGamalCFRate`. -/
lemma coverElGamalCFRate_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    coverElGamalCFRate W =
      sSup {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
        (Q : CEGScheme X_s X_r Y_r Y_hat), CEGFeasible W Q ∧
          r = pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
            (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)} := rfl

/-- Joint 4-tuple PMF `(X_s, X_r, Y_r, Y_d)` induced by `p : PMF (X_s × X_r)` and channel `W`. -/
def relayJointPMF (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (p : PMF (X_s × X_r)) :
    PMF (X_s × X_r × Y_r × Y_d) :=
  p.bind fun ⟨xs, xr⟩ ↦ (W xs xr).map fun ⟨yr, yd⟩ ↦ (xs, xr, yr, yd)

/-- Definitional unfolding of `relayJointPMF`. -/
lemma relayJointPMF_def (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (p : PMF (X_s × X_r)) :
    relayJointPMF W p = p.bind fun ⟨xs, xr⟩ ↦ (W xs xr).map fun ⟨yr, yd⟩ ↦ (xs, xr, yr, yd) :=
  rfl

/-- Pointwise evaluation of `relayJointPMF`. -/
@[simp, grind =]
theorem relayJointPMF_apply (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (p : PMF (X_s × X_r))
    (xs : X_s) (xr : X_r) (yr : Y_r) (yd : Y_d) :
    relayJointPMF W p (xs, xr, yr, yd) = p (xs, xr) * W xs xr (yr, yd) := by
  classical
  rw [relayJointPMF, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · rw [PMF.map_apply, tsum_eq_single (yr, yd)]
    · simp
    · rintro ⟨yr', yd'⟩ hy'; simp [hy'.symm]
  · rintro ⟨xs', xr'⟩ hx'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro ⟨yr', yd'⟩
    simp only [ite_eq_right_iff, Prod.mk.injEq]
    rintro ⟨rfl, rfl, _, _⟩
    exact False.elim (hx' rfl)

/-- Decode-forward achievable rate `R_{\mathrm{DF}}(W) = \max_{p(x_s, x_r)}
\min\{I(X_s ; Y_r | X_r), I(X_s, X_r ; Y_d)\}` (`\label{RDF}`, eq. (124)). -/
def decodeForwardRate [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : ℝ :=
  sSup {r : ℝ | ∃ p : PMF (X_s × X_r),
    r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
      (fun z ↦ z.2.1))
      (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))}

/-- Definitional unfolding of `decodeForwardRate`. -/
lemma decodeForwardRate_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    decodeForwardRate W =
      sSup {r : ℝ | ∃ p : PMF (X_s × X_r),
        r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
          (fun z ↦ z.2.1))
          (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))} := rfl

/-- Cover–El Gamal cut-set outer bound `R_{\mathrm{cut-set}}(W) = \max_{p(x_s, x_r)}
\min\{I(X_s ; Y_r, Y_d | X_r), I(X_s, X_r ; Y_d)\}`. -/
def cutSetBound [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) : ℝ :=
  sSup {r : ℝ | ∃ p : PMF (X_s × X_r),
    r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2))
      (fun z ↦ z.2.1))
      (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))}

/-- Definitional unfolding of `cutSetBound`. -/
lemma cutSetBound_def [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    cutSetBound W =
      sSup {r : ℝ | ∃ p : PMF (X_s × X_r),
        r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2))
          (fun z ↦ z.2.1))
          (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))} := rfl

/-- Upper boundedness of the cut-set optimization set. -/
theorem bddAbove_cutSetBound [Fintype X_s] [Fintype X_r]
    [Fintype Y_r] [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    BddAbove {r : ℝ | ∃ p : PMF (X_s × X_r),
      r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2))
        (fun z ↦ z.2.1))
        (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))} := by
  refine ⟨Real.logb 2 (Fintype.card X_s), ?_⟩
  rintro r ⟨p, rfl⟩
  refine (min_le_left _ _).trans ?_
  rw [pmfCondMutualInfo_eq_sub]
  have h1 := pmfCondEntropy_le_logb_card (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.1)
  have h2 := pmfCondEntropy_nonneg (relayJointPMF W p) (fun z ↦ z.1)
    (fun z ↦ ((z.2.2.1, z.2.2.2), z.2.1))
  linarith

/-- Pointwise bound `min(I(X_s ; Y_r, Y_d | X_r), I(X_s, X_r ; Y_d)) ≤ cutSetBound W`. -/
theorem min_le_cutSetBound [Fintype X_s] [Fintype X_r]
    [Fintype Y_r] [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d)
    (p : PMF (X_s × X_r)) :
    min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2))
      (fun z ↦ z.2.1))
      (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2)) ≤
      cutSetBound W :=
  le_csSup (bddAbove_cutSetBound W) ⟨p, rfl⟩

/-- Nonnegativity of `decodeForwardRate`. -/
theorem decodeForwardRate_nonneg [Fintype X_s] [Fintype X_r] [Nonempty X_s] [Nonempty X_r]
    [Fintype Y_r] [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    0 ≤ decodeForwardRate W := by
  have hbdd : BddAbove {r : ℝ | ∃ p : PMF (X_s × X_r),
      r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
        (fun z ↦ z.2.1))
        (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2))} := by
    refine ⟨Real.logb 2 (Fintype.card X_s), ?_⟩
    rintro r ⟨p, rfl⟩
    refine (min_le_left _ _).trans ?_
    rw [pmfCondMutualInfo_eq_sub]
    linarith [pmfCondEntropy_le_logb_card (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.1),
      pmfCondEntropy_nonneg (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.1))]
  let p₀ := PMF.uniformFintype (X_s × X_r)
  exact (le_min (pmfCondMutualInfo_nonneg _ _ _ _) (pmfPairMutualInfo_nonneg _ _ _)).trans
    (le_csSup hbdd ⟨p₀, rfl⟩)

/-- `decodeForwardRate W ≤ cutSetBound W`. -/
theorem decodeForwardRate_le_cutSetBound [Fintype X_s] [Fintype X_r] [Nonempty X_s] [Nonempty X_r]
    [Fintype Y_r] [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    decodeForwardRate W ≤ cutSetBound W := by
  rw [decodeForwardRate_def]
  have hne : {r : ℝ | ∃ p : PMF (X_s × X_r),
      r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
        (fun z ↦ z.2.1))
        (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1))
          (fun z ↦ z.2.2.2))}.Nonempty :=
    ⟨_, PMF.uniformFintype (X_s × X_r), rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨p, rfl⟩
  have hdpi : pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
      (fun z ↦ z.2.1) ≤
      pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2))
        (fun z ↦ z.2.1) :=
    pmfCondMutualInfo_comp_right_le (relayJointPMF W p) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2)) Prod.fst (fun z ↦ z.2.1)
  exact (min_le_min hdpi le_rfl).trans (min_le_cutSetBound W p)

/-- Every `IndFeasible` scheme embeds into `CEGFeasible` with the same objective mutual information.
-/
private lemma indFeasible_to_cegFeasible [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Fintype Y_hat] [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (hP : IndFeasible W P) :
    ∃ Q : CEGScheme X_s X_r Y_r Y_hat, CEGFeasible W Q ∧
      pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
  let Q : CEGScheme X_s X_r Y_r Y_hat :=
    { inputPMF := P.inputPMF
      fwdComp := fun yr xr ↦ bayesPosterior (P.compPrior xr) (fun yh ↦ P.revComp yh xr) yr }
  have hjoint : cegJointPMF W Q = cfJointPMF W P := by
    ext ⟨xs, xr, yhat, yr, yd⟩
    rw [cegJointPMF_apply, cfJointPMF_apply]
  refine ⟨Q, ?_, ?_⟩
  · rw [CEGFeasible, hjoint]
    have hmono : pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) ≤
        pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) := by
      have hswap :
          pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.2.2) (fun z ↦ (z.2.2.1, z.2.1)) =
            pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.2.2) (fun z ↦ (z.2.1, z.2.2.1)) :=
        le_antisymm
          (pmfCondMutualInfo_comp_right_le (cfJointPMF W P) (fun z ↦ z.2.2.2.2)
            (fun z ↦ (z.2.1, z.2.2.1)) Prod.swap (fun _ ↦ ()))
          (pmfCondMutualInfo_comp_right_le (cfJointPMF W P) (fun z ↦ z.2.2.2.2)
            (fun z ↦ (z.2.2.1, z.2.1)) Prod.swap (fun _ ↦ ()))
      rw [pmfPairMutualInfo_comm (cfJointPMF W P) (fun z ↦ z.2.1),
        pmfPairMutualInfo_comm (cfJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1)), hswap,
        pmfPairMutualInfo_prod_right]
      linarith [pmfCondMutualInfo_nonneg (cfJointPMF W P) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.2.1)
        (fun z ↦ z.2.1)]
    exact le_of_lt (hP.2.2.trans_le hmono)
  · rw [hjoint]

/-- Every `CorFeasible` scheme embeds into `CEGFeasible` with the same objective mutual information.
-/
private lemma corFeasible_to_cegFeasible [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Fintype Y_hat] [Nonempty Y_r] [Nonempty Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (hP : CorFeasible W P) :
    ∃ Q : CEGScheme X_s X_r Y_r Y_hat, CEGFeasible W Q ∧
      pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
  let Q : CEGScheme X_s X_r Y_r Y_hat :=
    { inputPMF := P.inputPMF
      fwdComp := fun yr xr ↦
        bayesPosterior (P.compPrior xr) (fun _ ↦ relayMarginalRelayChannel W P xr) yr }
  have hjoint : cegJointPMF W Q = forJointPMF W P := by
    ext ⟨xs, xr, yhat, yr, yd⟩
    rw [cegJointPMF_apply, forJointPMF_apply]
  refine ⟨Q, ?_, ?_⟩
  · rw [CEGFeasible, hjoint]
    exact le_of_lt hP.2
  · rw [hjoint]

/-- Upper boundedness of the Cover–El Gamal compress-forward optimization set. -/
theorem bddAbove_coverElGamalCFRate [Fintype X_s] [Fintype X_r]
    [Fintype Y_r] [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    BddAbove {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
      (Q : CEGScheme X_s X_r Y_r Y_hat), CEGFeasible W Q ∧
        r = pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
          (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)} := by
  refine ⟨Real.logb 2 (Fintype.card X_s), ?_⟩
  rintro r ⟨Y_hat, _, _, Q, _, rfl⟩
  rw [pmfCondMutualInfo_eq_sub]
  have h1 := pmfCondEntropy_le_logb_card (cegJointPMF W Q) (fun z ↦ z.1) (fun z ↦ z.2.1)
  have h2 := pmfCondEntropy_nonneg (cegJointPMF W Q) (fun z ↦ z.1)
    (fun z ↦ ((z.2.2.1, z.2.2.2.2), z.2.1))
  linarith

private lemma exists_trivial_cegFeasible [Finite X_s] [Fintype X_r] [Nonempty X_s] [Nonempty X_r]
    [Fintype Y_r] [Fintype Y_d] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    ∃ Q₀ : CEGScheme X_s X_r Y_r Unit, CEGFeasible W Q₀ := by
  let _ := Fintype.ofFinite X_s
  let Q₀ : CEGScheme X_s X_r Y_r Unit :=
    { inputPMF := PMF.uniformFintype (X_s × X_r)
      fwdComp := fun _ _ ↦ PMF.pure () }
  refine ⟨Q₀, ?_⟩
  rw [CEGFeasible]
  have h0 : pmfCondMutualInfo (cegJointPMF W Q₀) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
      (fun z ↦ z.2.1) = 0 := by
    rw [pmfCondMutualInfo_eq_sub, pmfCondEntropy_def, pmfCondEntropy_def]
    have h1 : condEntropyRVBits (cegJointPMF W Q₀) ((fun _ : X_r ↦ ()) ∘ fun z ↦ z.2.1)
        (fun z ↦ z.2.1) = 0 :=
      condEntropyRVBits_comp_self (cegJointPMF W Q₀) (fun _ : X_r ↦ ()) (fun z ↦ z.2.1)
    have h2 : condEntropyRVBits (cegJointPMF W Q₀)
        ((fun _ : Y_r × X_r ↦ ()) ∘ fun z ↦ (z.2.2.2.1, z.2.1))
        (fun z ↦ (z.2.2.2.1, z.2.1)) = 0 :=
      condEntropyRVBits_comp_self (cegJointPMF W Q₀) (fun _ : Y_r × X_r ↦ ())
        (fun z ↦ (z.2.2.2.1, z.2.1))
    rw [h1, h2, sub_self]
  rw [h0]
  exact pmfPairMutualInfo_nonneg _ _ _

private lemma pmf_map_prod5_equiv {A B C C' D E : Type*}
    (J : PMF (A × B × C × D × E)) (e : C ≃ C')
    (a : A) (b : B) (c' : C') (d : D) (e' : E) :
    (J.map fun z : A × B × C × D × E ↦ (z.1, z.2.1, e z.2.2.1, z.2.2.2.1, z.2.2.2.2))
        (a, b, c', d, e') =
      J (a, b, e.symm c', d, e') := by
  classical
  rw [PMF.map_apply, tsum_eq_single (a, b, e.symm c', d, e')]
  · simp
  · rintro ⟨a₁, b₁, c₁, d₁, e₁⟩ hne
    split_ifs with heq
    · exfalso
      apply hne
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, hc, rfl, rfl⟩
      rw [e.symm_apply_eq.mpr hc]
    · rfl

private lemma bayesPosterior_map_equiv {A A' B : Type*}
    [Fintype A] [Fintype A'] [Nonempty A] [Nonempty A']
    (p : PMF A) (K : A → PMF B) (e : A ≃ A') (b : B) (a' : A') :
    bayesPosterior (p.map e) (fun u' ↦ K (e.symm u')) b a' =
      bayesPosterior p K b (e.symm a') := by
  classical
  have hp : ∀ u' : A', (p.map e) u' = p (e.symm u') := fun u' ↦ by
    rw [PMF.map_apply, tsum_eq_single (e.symm u')]
    · simp
    · intro u hu
      simp [show u' ≠ e u from fun h ↦ hu (e.symm_apply_eq.mpr h).symm]
  have hden : (∑ u' : A', ((p.map e) u').toReal * (K (e.symm u') b).toReal) =
      ∑ u : A, (p u).toReal * (K u b).toReal := by
    simp_rw [hp]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  by_cases h0 : (∑ u : A, (p u).toReal * (K u b).toReal) = 0
  · have h0' : (∑ u' : A', ((p.map e) u').toReal * (K (e.symm u') b).toReal) = 0 :=
      hden.trans h0
    rw [bayesPosterior_def, bayesPosterior_def]
    dsimp only
    split_ifs
    rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_congr e]
  · have h0' : (∑ u' : A', ((p.map e) u').toReal * (K (e.symm u') b).toReal) ≠ 0 :=
      fun h ↦ h0 (hden.symm.trans h)
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)).mp
    rw [toReal_bayesPosterior_apply _ _ _ h0' a',
      toReal_bayesPosterior_apply _ _ _ h0 (e.symm a'), hp a', hden]

private lemma reindex_cegFeasible {X_s X_r Y_r Y_d Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d] [Fintype Y_hat]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (Q : CEGScheme X_s X_r Y_r Y_hat)
    (hQ : CEGFeasible W Q) :
    ∃ Q' : CEGScheme X_s X_r Y_r (Fin (Fintype.card Y_hat)), CEGFeasible W Q' ∧
      pmfCondMutualInfo (cegJointPMF W Q') (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
  classical
  let e : Y_hat ≃ Fin (Fintype.card Y_hat) := Fintype.equivFin Y_hat
  let Q' : CEGScheme X_s X_r Y_r (Fin (Fintype.card Y_hat)) :=
    { inputPMF := Q.inputPMF
      fwdComp := fun yr xr ↦ (Q.fwdComp yr xr).map e }
  let φ : (X_s × X_r × Y_hat × Y_r × Y_d) →
      (X_s × X_r × Fin (Fintype.card Y_hat) × Y_r × Y_d) :=
    fun z ↦ (z.1, z.2.1, e z.2.2.1, z.2.2.2.1, z.2.2.2.2)
  have hjoint : cegJointPMF W Q' = (cegJointPMF W Q).map φ := by
    ext ⟨xs, xr, yh', yr, yd⟩
    rw [pmf_map_prod5_equiv, cegJointPMF_apply, cegJointPMF_apply]
    dsimp only [Q']
    rw [PMF.map_apply, tsum_eq_single (e.symm yh')]
    · simp
    · intro yh hyh
      simp [show yh' ≠ e yh from fun h ↦ hyh (e.symm_apply_eq.mpr h).symm]
  have hmi1 : pmfCondMutualInfo (cegJointPMF W Q') (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
      (fun z ↦ z.2.1) =
      pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
        (fun z ↦ z.2.1) := by
    rw [hjoint, pmfCondMutualInfo_map]
    exact condMutualInfoRVBits_comp_equiv_left (cegJointPMF W Q) e
      (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
  have hmi2 : pmfPairMutualInfo (cegJointPMF W Q') (fun z ↦ (z.2.2.1, z.2.1))
      (fun z ↦ z.2.2.2.2) =
      pmfPairMutualInfo (cegJointPMF W Q) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) := by
    rw [pmfPairMutualInfo_def, pmfPairMutualInfo_def, hjoint, pmfCondMutualInfo_map]
    exact condMutualInfoRVBits_comp_equiv_left (cegJointPMF W Q)
      (e.prodCongr (Equiv.refl X_r)) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2)
      (fun _ ↦ ())
  have hmi3 : pmfCondMutualInfo (cegJointPMF W Q') (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo (cegJointPMF W Q) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
    rw [hjoint, pmfCondMutualInfo_map]
    exact condMutualInfoRVBits_comp_equiv_snd (cegJointPMF W Q)
      (e.prodCongr (Equiv.refl Y_d)) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
      (fun z ↦ z.2.1)
  refine ⟨Q', ?_, hmi3⟩
  rw [CEGFeasible, hmi1, hmi2]
  exact hQ

/-- Reindexing the auxiliary compression alphabet `Y_hat` along an equivalence `e : Y_hat ≃ Y_hat'`
preserves `IsIndScheme`, `IsCorScheme`, `IndFeasible`, `CorFeasible`, and both single-letter
compress-forward mutual-information objectives (`mainresult.tex` eqs. (4), (114), (119)). -/
theorem exists_cfScheme_reindex {X_s X_r Y_r Y_d Y_hat Y_hat' : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Fintype Y_hat] [Fintype Y_hat'] [Nonempty Y_r] [Nonempty Y_hat] [Nonempty Y_hat']
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) (P : CFScheme X_s X_r Y_r Y_hat)
    (e : Y_hat ≃ Y_hat') :
    ∃ P' : CFScheme X_s X_r Y_r Y_hat',
      (IsIndScheme P' ↔ IsIndScheme P) ∧
      (IsCorScheme W P' ↔ IsCorScheme W P) ∧
      (IndFeasible W P' ↔ IndFeasible W P) ∧
      (CorFeasible W P' ↔ CorFeasible W P) ∧
      pmfCondMutualInfo (cfJointPMF W P') (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) ∧
      pmfCondMutualInfo (forJointPMF W P') (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) =
      pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
  classical
  let P' : CFScheme X_s X_r Y_r Y_hat' :=
    { inputPMF := P.inputPMF
      revComp := fun yh' xr ↦ P.revComp (e.symm yh') xr
      compPrior := fun xr ↦ (P.compPrior xr).map e }
  have hprior : ∀ (xr : X_r) (yh' : Y_hat'),
      P'.compPrior xr yh' = P.compPrior xr (e.symm yh') := fun xr yh' ↦ by
    dsimp only [P']
    rw [PMF.map_apply, tsum_eq_single (e.symm yh')]
    · simp
    · intro yh hyh
      simp [show yh' ≠ e yh from fun h ↦ hyh (e.symm_apply_eq.mpr h).symm]
  have hmarg : relayMarginalRelayChannel W P' = relayMarginalRelayChannel W P := rfl
  have hind : IsIndScheme P' ↔ IsIndScheme P := Iff.rfl
  have hcor : IsCorScheme W P' ↔ IsCorScheme W P := by
    rw [isCorScheme_def, isCorScheme_def]
    constructor
    · intro h xr yh hyh
      have hyh' : P'.compPrior xr (e yh) ≠ 0 := by rwa [hprior, e.symm_apply_apply]
      simpa [P', hmarg] using h xr (e yh) hyh'
    · intro h xr yh' hyh'
      rw [hprior] at hyh'
      simpa [P', hmarg] using h xr (e.symm yh') hyh'
  let φ : (X_s × X_r × Y_hat × Y_r × Y_d) → (X_s × X_r × Y_hat' × Y_r × Y_d) :=
    fun z ↦ (z.1, z.2.1, e z.2.2.1, z.2.2.2.1, z.2.2.2.2)
  have hcf : cfJointPMF W P' = (cfJointPMF W P).map φ := by
    ext ⟨xs, xr, yh', yr, yd⟩
    rw [pmf_map_prod5_equiv, cfJointPMF_apply, cfJointPMF_apply]
    congr 1
    exact bayesPosterior_map_equiv (P.compPrior xr) (fun yh ↦ P.revComp yh xr) e yr yh'
  have hfor : forJointPMF W P' = (forJointPMF W P).map φ := by
    ext ⟨xs, xr, yh', yr, yd⟩
    rw [pmf_map_prod5_equiv, forJointPMF_apply, forJointPMF_apply]
    congr 1
    exact bayesPosterior_map_equiv (P.compPrior xr)
      (fun _ ↦ relayMarginalRelayChannel W P xr) e yr yh'
  have hEnt : ∀ J : PMF (X_s × X_r × Y_hat × Y_r × Y_d),
      pmfCondEntropy (J.map φ) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) =
        pmfCondEntropy J (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) := fun J ↦
    pmfCondEntropy_map J φ _ _
  have hMI1 : ∀ J : PMF (X_s × X_r × Y_hat × Y_r × Y_d),
      pmfCondMutualInfo (J.map φ) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) =
        pmfCondMutualInfo J (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) := fun J ↦ by
    rw [pmfCondMutualInfo_map]
    exact condMutualInfoRVBits_comp_equiv_left J e
      (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
  have hMI2 : ∀ J : PMF (X_s × X_r × Y_hat × Y_r × Y_d),
      pmfPairMutualInfo (J.map φ) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) =
        pmfPairMutualInfo J (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) := fun J ↦ by
    rw [pmfPairMutualInfo_def, pmfPairMutualInfo_def, pmfCondMutualInfo_map]
    rfl
  have hMI3 : ∀ J : PMF (X_s × X_r × Y_hat × Y_r × Y_d),
      pmfPairMutualInfo (J.map φ) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) =
        pmfPairMutualInfo J (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) := fun J ↦ by
    rw [pmfPairMutualInfo_def, pmfPairMutualInfo_def, pmfCondMutualInfo_map]
    exact condMutualInfoRVBits_comp_equiv_left J (e.prodCongr (Equiv.refl X_r))
      (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) (fun _ ↦ ())
  have hObj : ∀ J : PMF (X_s × X_r × Y_hat × Y_r × Y_d),
      pmfCondMutualInfo (J.map φ) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
          (fun z ↦ z.2.1) =
        pmfCondMutualInfo J (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) :=
    fun J ↦ by
      rw [pmfCondMutualInfo_map]
      exact condMutualInfoRVBits_comp_equiv_snd J (e.prodCongr (Equiv.refl Y_d))
        (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)
  refine ⟨P', hind, hcor, ?_, ?_, ?_, ?_⟩
  · rw [indFeasible_def, indFeasible_def, hind, hfor, hcf, hEnt, hEnt, hMI1, hMI2]
  · rw [corFeasible_def, corFeasible_def, hcor, hfor, hMI1, hMI3]
  · rw [hcf, hObj]
  · rw [hfor, hObj]

private lemma sSup_cfRate_eq_sSup_card
    {X_s X_r Y_r : Type*} [Fintype X_r] [Nonempty X_r]
    (PredXr : CFScheme X_s X_r Y_r X_r → Prop)
    (objXr : CFScheme X_s X_r Y_r X_r → ℝ)
    (Pred0 : ∀ {Y_hat : Type} [Fintype Y_hat] [Nonempty Y_hat],
      CFScheme X_s X_r Y_r Y_hat → Prop)
    (obj0 : ∀ {Y_hat : Type} [Fintype Y_hat] [Nonempty Y_hat],
      CFScheme X_s X_r Y_r Y_hat → ℝ)
    (h0toXr : ∀ {Y_hat : Type} [Fintype Y_hat] [Nonempty Y_hat]
      (P : CFScheme X_s X_r Y_r Y_hat),
      Y_hat ≃ X_r →
      ∃ P' : CFScheme X_s X_r Y_r X_r, (PredXr P' ↔ Pred0 P) ∧ objXr P' = obj0 P)
    (hXrto0 : ∀ (P : CFScheme X_s X_r Y_r X_r),
      ∃ P' : CFScheme X_s X_r Y_r (Fin (Fintype.card X_r)),
        (Pred0 P' ↔ PredXr P) ∧ obj0 P' = objXr P)
    (hbdd : BddAbove {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, PredXr P ∧ r = objXr P}) :
    sSup {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, PredXr P ∧ r = objXr P} =
      sSup {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
        (_ : Fintype.card Y_hat = Fintype.card X_r) (P : CFScheme X_s X_r Y_r Y_hat),
        Pred0 P ∧ r = obj0 P} := by
  have _ : Nonempty (Fin (Fintype.card X_r)) := ⟨⟨0, Fintype.card_pos⟩⟩
  set S₁ := {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, PredXr P ∧ r = objXr P}
  set S₂ := {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
    (_ : Fintype.card Y_hat = Fintype.card X_r) (P : CFScheme X_s X_r Y_r Y_hat),
    Pred0 P ∧ r = obj0 P}
  have hsub : S₂ ⊆ S₁ := by
    rintro r ⟨Y_hat, _, _, hcard, P, hP, rfl⟩
    obtain ⟨P', hPred, hobj⟩ := h0toXr P (Fintype.equivOfCardEq hcard)
    exact ⟨P', hPred.mpr hP, hobj.symm⟩
  rcases S₁.eq_empty_or_nonempty with h1e | ⟨r₀, P₀, hP₀, rfl⟩
  · have h2e : S₂ = ∅ := Set.eq_empty_of_subset hsub h1e
    rw [h1e, h2e]
  · have hne₂ : S₂.Nonempty := by
      obtain ⟨P', hPred, hobj⟩ := hXrto0 P₀
      exact ⟨_, Fin (Fintype.card X_r), inferInstance, inferInstance, Fintype.card_fin _, P',
        hPred.mpr hP₀, hobj.symm⟩
    refine le_antisymm ?_ (csSup_le_csSup hbdd hne₂ hsub)
    refine csSup_le ⟨_, P₀, hP₀, rfl⟩ ?_
    rintro r ⟨P, hP, rfl⟩
    obtain ⟨P', hPred, hobj⟩ := hXrto0 P
    rw [← hobj]
    exact le_csSup (hbdd.mono hsub)
      ⟨Fin (Fintype.card X_r), inferInstance, inferInstance, Fintype.card_fin _, P',
        hPred.mpr hP, rfl⟩

/-- `uncoordinatedCFRate W` is invariant under replacing the fixed auxiliary alphabet
`Y_hat := X_r` by the supremum over all finite nonempty types `Y_hat` with
`Fintype.card Y_hat = Fintype.card X_r` (`mainresult.tex` eqs. (4), (114)). -/
theorem uncoordinatedCFRate_eq_sSup_card [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Nonempty Y_r] [Nonempty X_r] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    uncoordinatedCFRate W =
      sSup {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
        (_ : Fintype.card Y_hat = Fintype.card X_r) (P : CFScheme X_s X_r Y_r Y_hat),
        IndFeasible W P ∧
        r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
          (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)} := by
  have _ : Nonempty (Fin (Fintype.card X_r)) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [uncoordinatedCFRate_def]
  refine sSup_cfRate_eq_sSup_card (fun P ↦ IndFeasible W P)
    (fun P ↦ pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1))
    (fun {_} _ _ P ↦ IndFeasible W P)
    (fun {_} _ _ P ↦ pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1))
    (fun {_} _ _ P e ↦ by
      obtain ⟨P', _, _, hInd, _, hobj, _⟩ := exists_cfScheme_reindex W P e
      exact ⟨P', hInd, hobj⟩)
    (fun P ↦ by
      obtain ⟨P', _, _, hInd, _, hobj, _⟩ :=
        exists_cfScheme_reindex W P (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      exact ⟨P', hInd, hobj⟩)
    ⟨Real.logb 2 (Fintype.card X_s), ?_⟩
  rintro r ⟨P, _, rfl⟩
  rw [pmfCondMutualInfo_eq_sub]
  linarith [pmfCondEntropy_le_logb_card (cfJointPMF W P) (fun z ↦ z.1) (fun z ↦ z.2.1),
    pmfCondEntropy_nonneg (cfJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ ((z.2.2.1, z.2.2.2.2), z.2.1))]

/-- `coordinatedCFRate W` is invariant under replacing the fixed auxiliary alphabet
`Y_hat := X_r` by the supremum over all finite nonempty types `Y_hat` with
`Fintype.card Y_hat = Fintype.card X_r` (`mainresult.tex` eqs. (4), (119)). -/
theorem coordinatedCFRate_eq_sSup_card [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
    [Nonempty Y_r] [Nonempty X_r] (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    coordinatedCFRate W =
      sSup {r : ℝ | ∃ (Y_hat : Type) (_ : Fintype Y_hat) (_ : Nonempty Y_hat)
        (_ : Fintype.card Y_hat = Fintype.card X_r) (P : CFScheme X_s X_r Y_r Y_hat),
        CorFeasible W P ∧
        r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
          (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)} := by
  have _ : Nonempty (Fin (Fintype.card X_r)) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [coordinatedCFRate_def]
  refine sSup_cfRate_eq_sSup_card (fun P ↦ CorFeasible W P)
    (fun P ↦ pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1))
    (fun {_} _ _ P ↦ CorFeasible W P)
    (fun {_} _ _ P ↦ pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1))
    (fun {_} _ _ P e ↦ by
      obtain ⟨P', _, _, _, hCor, _, hobj⟩ := exists_cfScheme_reindex W P e
      exact ⟨P', hCor, hobj⟩)
    (fun P ↦ by
      obtain ⟨P', _, _, _, hCor, _, hobj⟩ :=
        exists_cfScheme_reindex W P (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      exact ⟨P', hCor, hobj⟩)
    ⟨Real.logb 2 (Fintype.card X_s), ?_⟩
  rintro r ⟨P, _, rfl⟩
  rw [pmfCondMutualInfo_eq_sub]
  linarith [pmfCondEntropy_le_logb_card (forJointPMF W P) (fun z ↦ z.1) (fun z ↦ z.2.1),
    pmfCondEntropy_nonneg (forJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ ((z.2.2.1, z.2.2.2.2), z.2.1))]

/-- `uncoordinatedCFRate W ≤ coverElGamalCFRate W`. -/
theorem uncoordinatedCFRate_le_coverElGamalCFRate [Fintype X_s] [Fintype X_r] [Nonempty X_s]
    [Nonempty X_r] [Fintype Y_r] [Fintype Y_d] [Nonempty Y_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    uncoordinatedCFRate W ≤ coverElGamalCFRate W := by
  rw [uncoordinatedCFRate_def, coverElGamalCFRate_def]
  set S_u := {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, IndFeasible W P ∧
    r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}
  rcases S_u.eq_empty_or_nonempty with h_empty | h_ne
  · rw [h_empty, Real.sSup_empty]
    obtain ⟨Q₀, hfeas0⟩ := exists_trivial_cegFeasible W
    exact (pmfCondMutualInfo_nonneg _ _ _ _).trans
      (le_csSup (bddAbove_coverElGamalCFRate W)
        ⟨Unit, inferInstance, inferInstance, Q₀, hfeas0, rfl⟩)
  · refine csSup_le h_ne ?_
    rintro r ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ_feas, hQ_eq⟩ := indFeasible_to_cegFeasible W P hP
    obtain ⟨Q', hQ'_feas, hQ'_eq⟩ := reindex_cegFeasible W Q hQ_feas
    have _ : Nonempty (Fin (Fintype.card X_r)) := ⟨⟨0, Fintype.card_pos⟩⟩
    rw [← hQ_eq, ← hQ'_eq]
    exact le_csSup (bddAbove_coverElGamalCFRate W)
      ⟨Fin (Fintype.card X_r), inferInstance, inferInstance, Q', hQ'_feas, rfl⟩

/-- `coordinatedCFRate W ≤ coverElGamalCFRate W`. -/
theorem coordinatedCFRate_le_coverElGamalCFRate [Fintype X_s] [Fintype X_r] [Nonempty X_s]
    [Nonempty X_r] [Fintype Y_r] [Fintype Y_d] [Nonempty Y_r]
    (W : DiscreteRelayChannel X_s X_r Y_r Y_d) :
    coordinatedCFRate W ≤ coverElGamalCFRate W := by
  rw [coordinatedCFRate_def, coverElGamalCFRate_def]
  set S_c := {r : ℝ | ∃ P : CFScheme X_s X_r Y_r X_r, CorFeasible W P ∧
    r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1)
      (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1)}
  rcases S_c.eq_empty_or_nonempty with h_empty | h_ne
  · rw [h_empty, Real.sSup_empty]
    obtain ⟨Q₀, hfeas0⟩ := exists_trivial_cegFeasible W
    exact (pmfCondMutualInfo_nonneg _ _ _ _).trans
      (le_csSup (bddAbove_coverElGamalCFRate W)
        ⟨Unit, inferInstance, inferInstance, Q₀, hfeas0, rfl⟩)
  · refine csSup_le h_ne ?_
    rintro r ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ_feas, hQ_eq⟩ := corFeasible_to_cegFeasible W P hP
    obtain ⟨Q', hQ'_feas, hQ'_eq⟩ := reindex_cegFeasible W Q hQ_feas
    have _ : Nonempty (Fin (Fintype.card X_r)) := ⟨⟨0, Fintype.card_pos⟩⟩
    rw [← hQ_eq, ← hQ'_eq]
    exact le_csSup (bddAbove_coverElGamalCFRate W)
      ⟨Fin (Fintype.card X_r), inferInstance, inferInstance, Q', hQ'_feas, rfl⟩

end CompressForwardRates

end Papers.arxiv_2609_15709

end
