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

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import Papers.arxiv_2609_15709.MarginalTypicality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Point-to-Point Discrete Memoryless Channel Converse via Significant Types

Empirical codeword types, polynomial type-counting bound `(n + 1)^|X|`, pigeonhole extraction of
constant-type subcodebooks, permutation invariance of conditional typical sets, sphere-packing
volume lower and upper bounds via `sharpCondTypicalSet` and centered `marginalTypicalSet`,
simplex compactness along type subsequences, Shannon's point-to-point channel capacity theorem
`operationalMaxCapacity W = infoCapacity W`, and counterexamples to literal eq. (104) and `n^K_T`.

## Main declarations

- `Papers.arxiv_2609_15709.codewordType`,
  `Papers.arxiv_2609_15709.card_range_codewordType_le`,
  `Papers.arxiv_2609_15709.exists_natPow_typeCount_lt_at_one`,
  `Papers.arxiv_2609_15709.exists_significantType_subcodebook`.
- `Papers.arxiv_2609_15709.exists_perm_eq_of_eq_symbolCount`,
  `Papers.arxiv_2609_15709.decodingSet`,
  `Papers.arxiv_2609_15709.min_card_inter_sharpCondTypicalSet_ge`.
- `Papers.arxiv_2609_15709.exists_condTypicalSet_not_subset_marginalTypicalSetLiteral`,
  `Papers.arxiv_2609_15709.le_infoCapacity_of_tendsto_maxBlockError_typicality`,
  `Papers.arxiv_2609_15709.exists_tendsto_typeInducedMarginal`,
  `Papers.arxiv_2609_15709.operationalMaxCapacity_eq_infoCapacity_section3`.

## Source correspondence

Formalizes Section 3 (`\label{pointtopoint:decodingsetprob}` through
`\label{mutualinformation}`) of `arXiv:2609.15709v2`
(`thepointtopointdiscretememorylesschannel.tex`).

## Formalization notes

- On line 38 of `thepointtopointdiscretememorylesschannel.tex`, the number of distinct length-`n`
  types over `X` is bounded by `n^{K_T}` for some constant `K_T`; at `n = 1` with `|X| ≥ 2`,
  `1^{K_T} = 1 < |X|` (`exists_natPow_typeCount_lt_at_one`). Using `(n + 1)^{|X|}`
  (`card_range_codewordType_le`) holds for all `n ≥ 0` and preserves logarithmic growth.
- On line 104, the inclusion
  `T^{(n)}_{\varepsilon_X}(Y_d | x_n) ⊆ T^{(n)}_{|X_s| \varepsilon_X}(Y_d)` fails under the
  literal uncentered marginal definition of eq. (263)
  (`exists_condTypicalSet_not_subset_marginalTypicalSetLiteral`) and holds under the centered
  definition `marginalTypicalSet`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory Real Set

private lemma log_two_pos_ptp : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Empirical codeword types and significant-type pigeonhole selection -/

section SignificantTypes

variable {X Y : Type*}

/-- Empirical symbol-count type `p^{(n)}(x) : X → Fin (n + 1)` recording `symbolCount a x ≤ n`
for every input symbol `a : X`. -/
def codewordType [DecidableEq X] {n : ℕ} (x : Fin n → X) : X → Fin (n + 1) :=
  fun a ↦ ⟨symbolCount a x, Nat.lt_succ_of_le (symbolCount_le a x)⟩

/-- Definitional unfolding of `codewordType`. -/
lemma codewordType_def [DecidableEq X] {n : ℕ} (x : Fin n → X) :
    codewordType x = fun a ↦ ⟨symbolCount a x, Nat.lt_succ_of_le (symbolCount_le a x)⟩ := rfl

/-- Two sequences share the same `codewordType` iff all their symbol counts agree. -/
theorem codewordType_eq_iff [DecidableEq X] {n : ℕ} (x x' : Fin n → X) :
    codewordType x = codewordType x' ↔ ∀ a : X, symbolCount a x = symbolCount a x' := by
  simp only [codewordType_def, funext_iff, Fin.ext_iff]

/-- Polynomial type-counting bound: the number of distinct length-`n` empirical types over finite
alphabet `X` is at most `(n + 1) ^ Fintype.card X`. -/
theorem card_range_codewordType_le [Fintype X] [DecidableEq X] (n : ℕ) :
    (Finset.univ.image (codewordType (X := X) (n := n))).card ≤ (n + 1) ^ Fintype.card X := by
  calc (Finset.univ.image (codewordType (X := X) (n := n))).card
      ≤ Fintype.card (X → Fin (n + 1)) := Finset.card_le_univ _
    _ = (n + 1) ^ Fintype.card X := by rw [Fintype.card_fun, Fintype.card_fin]

/-- **Counterexample (`thepointtopointdiscretememorylesschannel.tex`, line 38)**: at
blocklength `n = 1` over `X = Bool`, there are `2` distinct codeword types (`(1, 0)` and `(0, 1)`),
exceeding `1 ^ K_T = 1` for every exponent `K_T : ℕ`. -/
theorem exists_natPow_typeCount_lt_at_one :
    ∀ K_T : ℕ, 1 ^ K_T < (Finset.univ.image (codewordType (X := Bool) (n := 1))).card := by
  intro K_T
  rw [one_pow]
  have hne : codewordType (fun _ : Fin 1 ↦ true) ≠ codewordType (fun _ : Fin 1 ↦ false) := by
    intro h
    have h0 := congrArg (fun z ↦ (z true).1) h
    simp [codewordType, symbolCount_def] at h0
  have htwo :
      ({codewordType (fun _ : Fin 1 ↦ true), codewordType (fun _ : Fin 1 ↦ false)} :
        Finset (Bool → Fin 2)) ⊆
        Finset.univ.image (codewordType (X := Bool) (n := 1)) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [Finset.mem_singleton.mp ht']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard : 2 ≤ (Finset.univ.image (codewordType (X := Bool) (n := 1))).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card htwo
  omega

/-- Significant-type pigeonhole selection: in any `(n, M)` block code `C` with `0 < M`, there is
a nonempty constant-type subcodebook `S : Finset (Fin M)` and base message `m₀ ∈ S` with
`M ≤ (n + 1) ^ Fintype.card X * S.card` and all `m ∈ S` sharing the symbol counts of `m₀`. -/
theorem exists_significantType_subcodebook [Fintype X] [DecidableEq X] {n M : ℕ} (hM : 0 < M)
    (C : ChannelBlockCode X Y n M) :
    ∃ (S : Finset (Fin M)) (m₀ : Fin M), m₀ ∈ S ∧ 1 ≤ S.card ∧
      M ≤ (n + 1) ^ Fintype.card X * S.card ∧
      ∀ m ∈ S, ∀ a : X, symbolCount a (C.encoder m) = symbolCount a (C.encoder m₀) := by
  classical
  let τ : Fin M → (X → Fin (n + 1)) := fun m ↦ codewordType (C.encoder m)
  let T : Finset (X → Fin (n + 1)) := Finset.univ.image τ
  let fiber : (X → Fin (n + 1)) → Finset (Fin M) := fun t ↦ Finset.univ.filter fun m ↦ τ m = t
  have hT_ne : T.Nonempty := ⟨τ ⟨0, hM⟩, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩
  obtain ⟨t₀, _, ht₀_max⟩ := Finset.exists_max_image T (fun t ↦ (fiber t).card) hT_ne
  have hsum : M = ∑ t ∈ T, (fiber t).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin M))) (t := T) (f := τ)
      (fun m _ ↦ Finset.mem_image_of_mem τ (Finset.mem_univ m))
    simpa [Fintype.card_fin] using h1
  have hle_T : M ≤ T.card * (fiber t₀).card := by
    calc M = ∑ t ∈ T, (fiber t).card := hsum
      _ ≤ ∑ _t ∈ T, (fiber t₀).card := Finset.sum_le_sum ht₀_max
      _ = T.card * (fiber t₀).card := by rw [Finset.sum_const, smul_eq_mul]
  have hT_card : T.card ≤ (n + 1) ^ Fintype.card X := by
    calc T.card ≤ Fintype.card (X → Fin (n + 1)) := Finset.card_le_univ T
      _ = (n + 1) ^ Fintype.card X := by rw [Fintype.card_fun, Fintype.card_fin]
  have hM_le : M ≤ (n + 1) ^ Fintype.card X * (fiber t₀).card :=
    hle_T.trans (Nat.mul_le_mul_right _ hT_card)
  have hS_pos : 0 < (fiber t₀).card := by
    by_contra h0
    have hcard0 : (fiber t₀).card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hcard0, mul_zero] at hM_le
    omega
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hS_pos
  refine ⟨fiber t₀, m₀, hm₀, hS_pos, hM_le, fun m hm ↦ ?_⟩
  have hm_eq : τ m = t₀ := (Finset.mem_filter.mp hm).2
  have hm₀_eq : τ m₀ = t₀ := (Finset.mem_filter.mp hm₀).2
  exact (codewordType_eq_iff (C.encoder m) (C.encoder m₀)).mp (hm_eq.trans hm₀_eq.symm)

end SignificantTypes

/-! ### Permutation equivalence, decoding sets, and sphere-packing volume bounds -/

section SpherePackingConverse

variable {X Y : Type*}

/-- Any two sequences `x, x' : Fin n → X` with identical symbol counts are related by a coordinate
permutation `σ : Equiv.Perm (Fin n)` (`eq. 66`). -/
theorem exists_perm_eq_of_eq_symbolCount [DecidableEq X] {n : ℕ} (x x' : Fin n → X)
    (hcnt : ∀ a : X, symbolCount a x = symbolCount a x') :
    ∃ σ : Equiv.Perm (Fin n), x' = x ∘ σ := by
  classical
  have hfib : ∀ a : X, Nonempty ({i : Fin n // x i = a} ≃ {i : Fin n // x' i = a}) := fun a ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have hc1 : Fintype.card {i : Fin n // x i = a} = symbolCount a x := by
      rw [symbolCount_def, Fintype.card_of_subtype (Finset.univ.filter fun i : Fin n ↦ x i = a)
        (fun i ↦ by simp)]
    have hc2 : Fintype.card {i : Fin n // x' i = a} = symbolCount a x' := by
      rw [symbolCount_def, Fintype.card_of_subtype (Finset.univ.filter fun i : Fin n ↦ x' i = a)
        (fun i ↦ by simp)]
    exact hc1.trans ((hcnt a).trans hc2.symm)
  let eFib : ∀ a : X, {i : Fin n // x i = a} ≃ {i : Fin n // x' i = a} :=
    fun a ↦ Classical.choice (hfib a)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv x').symm.trans
      ((Equiv.sigmaCongrRight fun a ↦ (eFib a).symm).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨σ, funext fun i ↦ ?_⟩
  exact ((eFib (x' i)).symm ⟨i, rfl⟩).2.symm

/-- Decoding set `A_m = {y | C.decoder y = m}` associated with message `m : Fin M`. -/
def decodingSet [Fintype Y] {n M : ℕ} (C : ChannelBlockCode X Y n M) (m : Fin M) :
    Finset (Fin n → Y) :=
  Finset.univ.filter fun y : Fin n → Y ↦ C.decoder y = m

/-- Definitional unfolding of `decodingSet`. -/
lemma decodingSet_def [Fintype Y] {n M : ℕ} (C : ChannelBlockCode X Y n M) (m : Fin M) :
    decodingSet C m = Finset.univ.filter fun y : Fin n → Y ↦ C.decoder y = m := rfl

/-- Membership characterization for `decodingSet`. -/
@[simp, grind =]
theorem mem_decodingSet_iff [Fintype Y] {n M : ℕ} {C : ChannelBlockCode X Y n M} {m : Fin M}
    {y : Fin n → Y} : y ∈ decodingSet C m ↔ C.decoder y = m := by
  simp [decodingSet_def]

/-- Decoding sets `decodingSet C m` for distinct messages `m` are pairwise disjoint. -/
theorem pairwiseDisjoint_decodingSet [Fintype Y] {n M : ℕ} (C : ChannelBlockCode X Y n M)
    (S : Finset (Fin M)) : Set.PairwiseDisjoint (S : Set (Fin M)) (decodingSet C) := by
  intro m₁ _ m₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((mem_decodingSet_iff.mp hy₁).symm.trans (mem_decodingSet_iff.mp hy₂))

/-- Correct decoding probability on `decodingSet C m` is at least `1 - maxBlockError W C`. -/
theorem one_sub_maxBlockError_le_condSeqSetProb [Fintype Y]
    {n M : ℕ} (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M)
    (m : Fin M) :
    1 - maxBlockError W C ≤ condSeqSetProb W (C.encoder m) (decodingSet C m) := by
  classical
  have hcompl : Finset.univ \ decodingSet C m =
      Finset.univ.filter fun y : Fin n → Y ↦ C.decoder y ≠ m := by
    ext y
    simp
  have herr_eq : codeWordError W C m =
      condSeqSetProb W (C.encoder m) (Finset.univ \ decodingSet C m) := by
    rw [codeWordError_def, hcompl, condSeqSetProb_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp [condSeqProb_def, condSeqPMF_def]
  have hadd := condSeqSetProb_add_compl W (C.encoder m) (decodingSet C m)
  have hle := codeWordError_le_maxBlockError W C m
  linarith

private lemma typeCondEntropy_eq_of_eq_symbolCount [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x x' : Fin n → X)
    (hcnt : ∀ a : X, symbolCount a x = symbolCount a x') :
    typeCondEntropy W hn x = typeCondEntropy W hn x' := by
  simp only [typeCondEntropy_def, hcnt]

private lemma typeOutputEntropy_eq_of_eq_symbolCount [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x x' : Fin n → X)
    (hcnt : ∀ a : X, symbolCount a x = symbolCount a x') :
    typeOutputEntropy W hn x = typeOutputEntropy W hn x' := by
  rw [typeOutputEntropy_def, typeOutputEntropy_def]
  congr 2
  ext b
  rw [← ENNReal.toReal_eq_toReal_iff' ((typeInducedOutputPMF W hn x).apply_ne_top b)
    ((typeInducedOutputPMF W hn x').apply_ne_top b),
    toReal_typeInducedOutputPMF_apply, toReal_typeInducedOutputPMF_apply]
  simp only [hcnt]

private lemma typeMutualInfo_eq_of_eq_symbolCount [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x x' : Fin n → X)
    (hcnt : ∀ a : X, symbolCount a x = symbolCount a x') :
    typeMutualInfo W hn x = typeMutualInfo W hn x' := by
  rw [typeMutualInfo_eq_sub, typeMutualInfo_eq_sub,
    typeOutputEntropy_eq_of_eq_symbolCount W hn x x' hcnt,
    typeCondEntropy_eq_of_eq_symbolCount W hn x x' hcnt]

private lemma marginalTypicalSet_eq_of_eq_symbolCount [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (ε : ℝ) (x x' : Fin n → X)
    (hcnt : ∀ a : X, symbolCount a x = symbolCount a x') :
    marginalTypicalSet W hn ε x = marginalTypicalSet W hn ε x' := by
  ext y
  rw [mem_marginalTypicalSet_iff, mem_marginalTypicalSet_iff]
  refine forall_congr' fun b ↦ ?_
  have hout : (typeInducedOutputPMF W hn x b).toReal = (typeInducedOutputPMF W hn x' b).toReal := by
    simp only [toReal_typeInducedOutputPMF_apply, hcnt]
  rw [hout]

/-- **Counterexample (`thepointtopointdiscretememorylesschannel.tex`, eq. 104)**: under
the literal uncentered marginal typical set `marginalTypicalSetLiteral` of eq. (263), the
inclusion `T^{(n)}_{\varepsilon_X}(Y_d | x) ⊆ T^{(n)}_{|X_s| \varepsilon_X}(Y_d)` fails when
`|X_s| * \varepsilon_X ≤ 1 / 2`. -/
theorem exists_condTypicalSet_not_subset_marginalTypicalSetLiteral :
    let W : DiscreteChannel Unit Bool := fun _ ↦ PMF.uniformFintype Bool
    let x : Fin 2 → Unit := fun _ ↦ ()
    ¬ (condTypicalSet W (1 / 3) x ⊆
      marginalTypicalSetLiteral (Y := Bool) (n := 2) ((Fintype.card Unit : ℝ) * (1 / 3))) := by
  intro W x hsub
  have hempty : marginalTypicalSetLiteral (Y := Bool) (n := 2)
      ((Fintype.card Unit : ℝ) * (1 / 3)) = ∅ :=
    exists_marginalTypicalSetLiteral_empty (by norm_num) (by norm_num)
  let y₀ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  have hy₀ : y₀ ∈ condTypicalSet W (1 / 3) x := by
    rw [mem_condTypicalSet_iff]
    intro a b
    rcases a with ⟨⟩
    have hcnt : symbolCount () x = 2 := by rw [symbolCount_def]; simp [x]
    have hW : (W () b).toReal = 1 / 2 := by
      rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
      norm_num
    have hj : jointSymbolCount () b x y₀ = 1 := by
      rw [jointSymbolCount_def]
      cases b with
      | true =>
        have hf : (Finset.univ.filter fun i : Fin 2 ↦ x i = () ∧ y₀ i = true) = {0} := by
          ext i
          fin_cases i <;> simp [x, y₀]
        rw [hf, Finset.card_singleton]
      | false =>
        have hf : (Finset.univ.filter fun i : Fin 2 ↦ x i = () ∧ y₀ i = false) = {1} := by
          ext i
          fin_cases i <;> simp [x, y₀]
        rw [hf, Finset.card_singleton]
    rw [hcnt, hW, hj]
    norm_num
  have hmem := hsub hy₀
  rw [hempty] at hmem
  exact Finset.notMem_empty y₀ hmem

/-- Minimum volume lower bound on `decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)`
(`eq. 99`) for messages `m` sharing the symbol counts of `x₀`. -/
theorem min_card_inter_sharpCondTypicalSet_ge [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n M : ℕ} (hn : 0 < n)
    (hε13 : sharpEps n ≤ 1 / 3) (hn_eps : 1 / (sharpEps n) ^ 2 < (n : ℝ))
    (C : ChannelBlockCode X Y n M) (x₀ : Fin n → X) (m : Fin M)
    (hcnt : ∀ a : X, symbolCount a (C.encoder m) = symbolCount a x₀) :
    (1 - maxBlockError W C -
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * (sharpEps n) ^ 2)) *
      Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) ≤
      ((decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)).card : ℝ) := by
  have hdec := one_sub_maxBlockError_le_condSeqSetProb W C m
  have htyp := one_sub_condTypicalSet_prob_le W hn (sharpEps_pos n) hn_eps (C.encoder m)
  rw [← sharpCondTypicalSet_def] at htyp
  have hinter_prob := condSeqSetProb_add_sub_one_le_inter W (C.encoder m)
    (decodingSet C m) (sharpCondTypicalSet W (C.encoder m))
  have h1 : 1 - maxBlockError W C ≤ condSeqSetProb W (C.encoder m) (decodingSet C m) := hdec
  have h2 : 1 - ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
      (4 * Real.sqrt n * (sharpEps n) ^ 2) ≤
      condSeqSetProb W (C.encoder m) (sharpCondTypicalSet W (C.encoder m)) := by linarith
  have hprob_le : 1 - maxBlockError W C -
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * (sharpEps n) ^ 2) ≤
      condSeqSetProb W (C.encoder m) (decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)) := by
    calc 1 - maxBlockError W C -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * (sharpEps n) ^ 2)
        = (1 - maxBlockError W C) +
            (1 - ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
              (4 * Real.sqrt n * (sharpEps n) ^ 2)) - 1 := by ring
      _ ≤ condSeqSetProb W (C.encoder m) (decodingSet C m) +
            condSeqSetProb W (C.encoder m) (sharpCondTypicalSet W (C.encoder m)) - 1 := by
          gcongr
      _ ≤ condSeqSetProb W (C.encoder m) (decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)) :=
          hinter_prob
  have hub_pt : ∀ y ∈ decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m),
      condSeqProb W (C.encoder m) y ≤
        Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) := by
    intro y hy
    have hy_typ : y ∈ sharpCondTypicalSet W (C.encoder m) := (Finset.mem_inter.mp hy).2
    rw [mem_sharpCondTypicalSet_iff] at hy_typ
    have hle := condSeqProb_le_exp_neg_typeCondEntropy W hn (sharpEps_pos n) hε13
      (C.encoder m) hy_typ
    rwa [typeCondEntropy_eq_of_eq_symbolCount W hn (C.encoder m) x₀ hcnt] at hle
  have hmass_ub :
      condSeqSetProb W (C.encoder m) (decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)) ≤
        ((decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)).card : ℝ) *
          Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) := by
    rw [condSeqSetProb_def]
    calc ∑ y ∈ decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m),
            condSeqProb W (C.encoder m) y
        ≤ ∑ _y ∈ decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m),
            Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
                Real.negMulLog (sharpEps n)))) :=
          Finset.sum_le_sum hub_pt
      _ = ((decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)).card : ℝ) *
            Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
                Real.negMulLog (sharpEps n)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (1 - maxBlockError W C -
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * (sharpEps n) ^ 2)) *
        Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))
      ≤ condSeqSetProb W (C.encoder m) (decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)) *
          Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) :=
        mul_le_mul_of_nonneg_right hprob_le (Real.exp_pos _).le
    _ ≤ (((decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)).card : ℝ) *
          Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))))) *
          Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x₀ -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) :=
        mul_le_mul_of_nonneg_right hmass_ub (Real.exp_pos _).le
    _ = ((decodingSet C m ∩ sharpCondTypicalSet W (C.encoder m)).card : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Point-to-point channel weak converse (`Theorem \ref{theorem:capacityofthepointtopointchannel}`,
eq. 20) proved directly by the Section 3 significant-type sphere-packing argument. -/
theorem le_infoCapacity_of_tendsto_maxBlockError_typicality [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} {M : ℕ → ℕ} {C : ∀ n, ChannelBlockCode X Y n (M n)}
    (hR : ∀ᶠ n in Filter.atTop, 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ))
    (herr : Filter.Tendsto (fun n ↦ maxBlockError W (C n)) Filter.atTop (nhds 0)) :
    R ≤ infoCapacity W := by
  classical
  have hY_nonempty : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_eps : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n * (sharpEps n) ^ 2)
      Filter.atTop Filter.atTop := by
    have hge : ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n * (sharpEps n) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]
      have hpow_le : (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hn1_pos hn1_le (by norm_num)
      have hsharp_sq : (sharpEps n) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [sharpEps_def, ← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num
      have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hn_pos.le _)
        _ = (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hn_pos.le _)
        _ = Real.sqrt n * (sharpEps n) ^ 2 := by
            rw [hsharp_sq, Real.sqrt_eq_rpow, mul_comm]
    exact Filter.tendsto_atTop_mono' Filter.atTop hge
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  let δ_typ : ℕ → ℝ := fun n ↦
    ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * Real.sqrt n * (sharpEps n) ^ 2)
  have hδ_typ_lim : Filter.Tendsto δ_typ Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * (Real.sqrt n * (sharpEps n) ^ 2))
        Filter.atTop Filter.atTop :=
      hsqrt_eps.const_mul_atTop (by norm_num)
    have hq : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
          (4 * (Real.sqrt n * (sharpEps n) ^ 2)))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
    exact hq.congr fun n ↦ by dsimp [δ_typ]; ring
  let errTot : ℕ → ℝ := fun n ↦ maxBlockError W (C n) + δ_typ n
  have herrTot_lim : Filter.Tendsto errTot Filter.atTop (nhds 0) := by
    simpa [errTot] using herr.add hδ_typ_lim
  have hev_eps13 : ∀ᶠ n : ℕ in Filter.atTop, sharpEps n ≤ 1 / 3 :=
    (tendsto_sharpEps_zero.eventually (gt_mem_nhds (by norm_num))).mono fun _ h ↦ h.le
  have hev_epsXY : ∀ᶠ n : ℕ in Filter.atTop,
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * sharpEps n ≤ 1 / 2 := by
    have hm : Filter.Tendsto
        (fun n : ℕ ↦ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * sharpEps n)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_sharpEps_zero
    exact (hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hev_inv_sq : ∀ᶠ n : ℕ in Filter.atTop, 1 / (sharpEps n) ^ 2 < (n : ℝ) := by
    filter_upwards [hsqrt_eps.eventually_gt_atTop 1, eventually_ge_atTop 1] with n hn_gt hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1 : 1 < (Real.sqrt n * (sharpEps n) ^ 2) ^ 2 := by nlinarith
    have h2 : (Real.sqrt n * (sharpEps n) ^ 2) ^ 2 = (n : ℝ) * ((sharpEps n) ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    have hlt : 1 < (n : ℝ) * (sharpEps n) ^ 2 := by
      by_contra hle
      push Not at hle
      have hsq_le : ((sharpEps n) ^ 2) ^ 2 ≤ (sharpEps n) ^ 2 := by
        have hle1 : (sharpEps n) ^ 2 ≤ 1 := by nlinarith [sharpEps_pos n, sharpEps_le_one n]
        nlinarith [sq_nonneg (sharpEps n)]
      nlinarith
    exact (div_lt_iff₀ (sq_pos_of_pos (sharpEps_pos n))).mpr hlt
  have hev_err : ∀ᶠ n : ℕ in Filter.atTop, errTot n < 1 / 2 :=
    herrTot_lim.eventually (gt_mem_nhds (by norm_num))
  let η : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else
      ((Fintype.card X : ℝ) * Real.logb 2 (n + 1) -
        Real.log (1 - min (errTot n) (1 / 2)) / Real.log 2) / (n : ℝ) +
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n) +
        (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
          Real.log ((Fintype.card Y : ℝ) + 2) +
          3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))) / Real.log 2
  have hη_lim : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have hlog_n1 : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card X : ℝ) * Real.logb 2 (n + 1)) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hratio : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ))
          Filter.atTop (nhds 0) := by
        have h_eq : ∀ᶠ n : ℕ in Filter.atTop,
            Real.log ((n : ℝ) + 1) / (n : ℝ) =
              Real.log (n : ℝ) / (n : ℝ) + Real.log (1 + 1 / (n : ℝ)) / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          have hid : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by field_simp
          rw [hid, Real.log_mul hn_pos.ne' (by positivity), add_div]
        have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
            Filter.atTop (nhds 0) := by
          have hsqrt : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt n)
              Filter.atTop (nhds 0) := by
            have hs : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n) Filter.atTop Filter.atTop := by
              have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
                tendsto_natCast_atTop_atTop
              exact hr.congr fun n ↦ (Real.sqrt_eq_rpow n).symm
            exact tendsto_const_nhds.div_atTop hs
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with n hn1
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (Nat.cast_nonneg n)
          · filter_upwards [eventually_ge_atTop 1] with n hn1
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
            have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) := by
              rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]
              norm_num
            have hle_2s : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
              linarith [Real.log_le_sub_one_of_pos hs_pos, hlog_sq]
            rw [div_le_div_iff₀ hn_pos hs_pos]
            calc Real.log (n : ℝ) * Real.sqrt n
                ≤ (2 * Real.sqrt n) * Real.sqrt n := mul_le_mul_of_nonneg_right hle_2s hs_pos.le
              _ = 2 * (Real.sqrt n * Real.sqrt n) := by ring
              _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
        have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ)) / (n : ℝ))
            Filter.atTop (nhds 0) := by
          have hl : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ)))
              Filter.atTop (nhds 0) := by
            have h1p : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
                tendsto_one_div_atTop_nhds_zero_nat
            have hcomp : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ)))
                Filter.atTop (nhds (Real.log 1)) :=
              (Real.continuousAt_log one_ne_zero).tendsto.comp h1p
            simpa [Real.log_one] using hcomp
          exact hl.div_atTop tendsto_natCast_atTop_atTop
        have hadd : Filter.Tendsto
            (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) + Real.log (1 + 1 / (n : ℝ)) / (n : ℝ))
            Filter.atTop (nhds 0) := by
          simpa using h1.add h2
        exact hadd.congr' (h_eq.mono fun _ h ↦ h.symm)
      have hconv : Filter.Tendsto
          (fun n : ℕ ↦ ((Fintype.card X : ℝ) / Real.log 2) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hratio
      refine hconv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.logb]
      ring
    have hlog_err : Filter.Tendsto
        (fun n : ℕ ↦ (-Real.log (1 - min (errTot n) (1 / 2)) / Real.log 2) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hm : Filter.Tendsto (fun n : ℕ ↦ 1 - min (errTot n) (1 / 2 : ℝ))
          Filter.atTop (nhds 1) := by
        have hmin : Filter.Tendsto (fun n : ℕ ↦ min (errTot n) (1 / 2 : ℝ))
            Filter.atTop (nhds 0) := by
          simpa using herrTot_lim.min (tendsto_const_nhds (x := (1 / 2 : ℝ)))
        simpa using tendsto_const_nhds.sub hmin
      have hl : Filter.Tendsto (fun n : ℕ ↦ -Real.log (1 - min (errTot n) (1 / 2)) / Real.log 2)
          Filter.atTop (nhds 0) := by
        have hln : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 - min (errTot n) (1 / 2)))
            Filter.atTop (nhds 0) := by
          have hcomp : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 - min (errTot n) (1 / 2)))
              Filter.atTop (nhds (Real.log 1)) :=
            (Real.continuousAt_log one_ne_zero).tendsto.comp hm
          simpa [Real.log_one] using hcomp
        simpa using hln.neg.div_const (Real.log 2)
      exact hl.div_atTop tendsto_natCast_atTop_atTop
    have hsharp_mul : Filter.Tendsto (fun n : ℕ ↦ (Fintype.card X : ℝ) * sharpEps n)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_sharpEps_zero
    have hneg_mul_X : Filter.Tendsto
        (fun n : ℕ ↦ Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))
        Filter.atTop (nhds 0) := by
      have hcomp : Filter.Tendsto
          (fun n : ℕ ↦ Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))
          Filter.atTop (nhds (Real.negMulLog 0)) :=
        Real.continuous_negMulLog.continuousAt.tendsto.comp hsharp_mul
      simpa [Real.negMulLog_zero] using hcomp
    have htyp_err : Filter.Tendsto
        (fun n : ℕ ↦ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n) +
          (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
            Real.log ((Fintype.card Y : ℝ) + 2) +
            3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))) / Real.log 2)
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto
          (fun n : ℕ ↦ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul tendsto_negMulLog_sharpEps_zero
      have hb1 : Filter.Tendsto
          (fun n : ℕ ↦ 4 * ((Fintype.card X : ℝ) * sharpEps n) *
            Real.log ((Fintype.card Y : ℝ) + 2))
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds.mul hsharp_mul).mul_const _)
      have hb2 : Filter.Tendsto
          (fun n : ℕ ↦ 3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hneg_mul_X
      have hb : Filter.Tendsto
          (fun n : ℕ ↦ (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
            Real.log ((Fintype.card Y : ℝ) + 2) +
            3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (hb1.add hb2)
      simpa using (ha.add hb).div_const (Real.log 2)
    have hsum_lim : Filter.Tendsto
        (fun n : ℕ ↦ (((Fintype.card X : ℝ) * Real.logb 2 (n + 1)) / (n : ℝ) +
          (-Real.log (1 - min (errTot n) (1 / 2)) / Real.log 2) / (n : ℝ)) +
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * Real.negMulLog (sharpEps n) +
            (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
              Real.log ((Fintype.card Y : ℝ) + 2) +
              3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))) / Real.log 2)
        Filter.atTop (nhds 0) := by
      simpa using (hlog_n1.add hlog_err).add htyp_err
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp only [η, Nat.ne_of_gt hn1, ite_false]
    ring
  have hev_bound : ∀ᶠ n : ℕ in Filter.atTop, R ≤ infoCapacity W + η n := by
    filter_upwards [hR, eventually_ge_atTop 1, hev_eps13, hev_epsXY, hev_inv_sq, hev_err] with
      n ⟨hM_ge, hR_le⟩ hn1 hε13 hεXY hn_eps herr_half
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    obtain ⟨S, m₀, _, hS_pos, hM_le, hcnt⟩ := exists_significantType_subcodebook hM_ge (C n)
    let x₀ : Fin n → X := (C n).encoder m₀
    have hinter_ge : ∀ m ∈ S,
        (1 - errTot n) * Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn1 x₀ -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) ≤
          ((decodingSet (C n) m ∩ sharpCondTypicalSet W ((C n).encoder m)).card : ℝ) := by
      intro m hm
      have h := min_card_inter_sharpCondTypicalSet_ge W hn1 hε13 hn_eps (C n) x₀ m
        (hcnt m hm)
      simpa [errTot, δ_typ, sub_sub] using h
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin (M n)))
        (fun m ↦ decodingSet (C n) m ∩ sharpCondTypicalSet W ((C n).encoder m)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      exact (pairwiseDisjoint_decodingSet (C n) S hm₁ hm₂ hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    let T_marg := marginalTypicalSet W hn1 ((Fintype.card X : ℝ) * sharpEps n) x₀
    have hunion_sub : S.biUnion (fun m ↦
        decodingSet (C n) m ∩ sharpCondTypicalSet W ((C n).encoder m)) ⊆ T_marg := by
      intro y hy
      obtain ⟨m, hmS, hym⟩ := Finset.mem_biUnion.mp hy
      have hy_typ : y ∈ sharpCondTypicalSet W ((C n).encoder m) := (Finset.mem_inter.mp hym).2
      rw [mem_sharpCondTypicalSet_iff] at hy_typ
      have hsub_m := condTypicalSet_subset_marginalTypicalSet W hn1
        ((C n).encoder m) hy_typ
      rwa [marginalTypicalSet_eq_of_eq_symbolCount W hn1 ((Fintype.card X : ℝ) * sharpEps n)
        ((C n).encoder m) x₀ (hcnt m hmS)] at hsub_m
    have hsum_card : (S.card : ℝ) * ((1 - errTot n) *
        Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn1 x₀ -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) ≤
        (T_marg.card : ℝ) := by
      have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
      calc (S.card : ℝ) * ((1 - errTot n) *
              Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn1 x₀ -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))))
          = ∑ _m ∈ S, (1 - errTot n) *
              Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn1 x₀ -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ S, ((decodingSet (C n) m ∩ sharpCondTypicalSet W ((C n).encoder m)).card : ℝ) :=
            Finset.sum_le_sum hinter_ge
        _ = ((S.biUnion fun m ↦ decodingSet (C n) m ∩
              sharpCondTypicalSet W ((C n).encoder m)).card : ℝ) := by
            exact_mod_cast (Finset.card_biUnion hdisj).symm
        _ ≤ (T_marg.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hunion_sub)
    let W_u : DiscreteChannel Unit Y := fun _ ↦ typeInducedOutputPMF W hn1 x₀
    let x_u : Fin n → Unit := fun _ ↦ ()
    have hTmarg_eq : T_marg = condTypicalSet W_u ((Fintype.card X : ℝ) * sharpEps n) x_u := by
      ext y
      rw [mem_marginalTypicalSet_iff, mem_condTypicalSet_iff]
      refine ⟨fun h a b ↦ ?_, fun h b ↦ ?_⟩
      · rcases a with ⟨⟩
        have hc : symbolCount () x_u = n := by rw [symbolCount_def]; simp [x_u]
        have hj : jointSymbolCount () b x_u y = symbolCount b y := by
          rw [jointSymbolCount_def, symbolCount_def]; simp [x_u]
        rw [hc, hj, div_self hn_pos.ne', mul_one]
        exact h b
      · have hc : symbolCount () x_u = n := by rw [symbolCount_def]; simp [x_u]
        have hj : jointSymbolCount () b x_u y = symbolCount b y := by
          rw [jointSymbolCount_def, symbolCount_def]; simp [x_u]
        have h0 := h () b
        rwa [hc, hj, div_self hn_pos.ne', mul_one] at h0
    have hHu_eq : typeCondEntropy W_u hn1 x_u = typeOutputEntropy W hn1 x₀ := by
      have hc : symbolCount () x_u = n := by rw [symbolCount_def]; simp [x_u]
      rw [typeCondEntropy_def, typeOutputEntropy_def]
      simp [hc, div_self hn_pos.ne', W_u]
    have hεX_pos : 0 < (Fintype.card X : ℝ) * sharpEps n := mul_pos hX_pos (sharpEps_pos n)
    have hεY_le : (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) * sharpEps n) ≤ 1 / 2 := by
      nlinarith
    have hub_marg := card_condTypicalSet_le_exp W_u hn1 hεX_pos hεY_le x_u
    rw [← hTmarg_eq, Fintype.card_unit, Nat.cast_one, one_mul, hHu_eq] at hub_marg
    have h1err_pos : 0 < 1 - errTot n := by linarith
    have hS_pos_real : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
    have hlhs_pos : 0 < (S.card : ℝ) * ((1 - errTot n) *
        Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn1 x₀ -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) :=
      mul_pos hS_pos_real (mul_pos h1err_pos (Real.exp_pos _))
    have hlog_cmp := Real.log_le_log hlhs_pos (hsum_card.trans hub_marg)
    rw [Real.log_mul hS_pos_real.ne' (mul_pos h1err_pos (Real.exp_pos _)).ne',
      Real.log_mul h1err_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog_cmp
    have hmin_eq : min (errTot n) (1 / 2) = errTot n := min_eq_left herr_half.le
    have hM_log : Real.logb 2 (M n) ≤
        Real.logb 2 S.card + (Fintype.card X : ℝ) * Real.logb 2 (n + 1) := by
      have hM_pos_real : (0 : ℝ) < M n := Nat.cast_pos.mpr hM_ge
      have hprod_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ Fintype.card X * (S.card : ℝ) := by positivity
      have hcast : ((M n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Fintype.card X * (S.card : ℝ) := by
        exact_mod_cast hM_le
      have hl := Real.log_le_log hM_pos_real hcast
      rw [Real.log_mul (by positivity) hS_pos_real.ne', Real.log_pow] at hl
      rw [Real.logb, Real.logb, Real.logb]
      have hdiv := div_le_div_of_nonneg_right hl log_two_pos_ptp.le
      push_cast at hdiv ⊢
      refine hdiv.trans_eq ?_
      ring
    have hlogb_S : Real.logb 2 S.card ≤
        (n : ℝ) * typeMutualInfo W hn1 x₀ +
          (-Real.log (1 - min (errTot n) (1 / 2)) / Real.log 2 +
            (n : ℝ) * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
              Real.negMulLog (sharpEps n) +
              (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
                Real.log ((Fintype.card Y : ℝ) + 2) +
                3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))) / Real.log 2)) := by
      rw [Real.logb, hmin_eq, typeMutualInfo_eq_sub, typeOutputEntropy_def, typeCondEntropy_def]
      have hdiv2 := div_le_div_of_nonneg_right hlog_cmp log_two_pos_ptp.le
      have h2ne : Real.log 2 ≠ 0 := log_two_pos_ptp.ne'
      simp only [typeOutputEntropy_def, typeCondEntropy_def] at hdiv2
      have hmul_cancel :
          Real.log 2 * (pmfShannonEntropyReal (typeInducedOutputPMF W hn1 x₀) / Real.log 2) =
            pmfShannonEntropyReal (typeInducedOutputPMF W hn1 x₀) :=
        mul_div_cancel₀ _ h2ne
      have hmul_cancel2 :
          Real.log 2 * ((∑ a : X, ((symbolCount a x₀ : ℝ) / (n : ℝ)) *
              pmfShannonEntropyReal (W a)) / Real.log 2) =
            ∑ a : X, ((symbolCount a x₀ : ℝ) / (n : ℝ)) * pmfShannonEntropyReal (W a) :=
        mul_div_cancel₀ _ h2ne
      rw [hmul_cancel, hmul_cancel2] at hdiv2
      set H_out := pmfShannonEntropyReal (typeInducedOutputPMF W hn1 x₀)
      set H_cond := ∑ a : X, ((symbolCount a x₀ : ℝ) / (n : ℝ)) * pmfShannonEntropyReal (W a)
      set e1 := ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)
      set e2 := (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
        Real.log ((Fintype.card Y : ℝ) + 2) +
        3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))
      have hl_eq :
          (Real.log ↑S.card + (Real.log (1 - errTot n) + (n : ℝ) * (H_cond - e1))) / Real.log 2 =
          Real.log ↑S.card / Real.log 2 + Real.log (1 - errTot n) / Real.log 2 +
            (n : ℝ) * (H_cond / Real.log 2) - (n : ℝ) * (e1 / Real.log 2) := by ring
      have hr_eq :
          ((n : ℝ) * (H_out + e2)) / Real.log 2 =
          (n : ℝ) * (H_out / Real.log 2) + (n : ℝ) * (e2 / Real.log 2) := by ring
      rw [hl_eq, hr_eq] at hdiv2
      have hgoal_eq :
          (n : ℝ) * (H_out / Real.log 2 - H_cond / Real.log 2) +
            (-Real.log (1 - errTot n) / Real.log 2 + (n : ℝ) * ((e1 + e2) / Real.log 2)) =
          ((n : ℝ) * (H_out / Real.log 2) + (n : ℝ) * (e2 / Real.log 2)) -
            (Real.log (1 - errTot n) / Real.log 2 + (n : ℝ) * (H_cond / Real.log 2) -
              (n : ℝ) * (e1 / Real.log 2)) := by ring
      rw [hgoal_eq]
      linarith
    have hdiv_rate : Real.logb 2 (M n) / (n : ℝ) ≤ typeMutualInfo W hn1 x₀ + η n := by
      rw [div_le_iff₀ hn_pos]
      have hη_eq :
          (typeMutualInfo W hn1 x₀ + η n) * (n : ℝ) =
          (n : ℝ) * typeMutualInfo W hn1 x₀ +
            ((Fintype.card X : ℝ) * Real.logb 2 (↑n + 1) +
              (-Real.log (1 - min (errTot n) (1 / 2)) / Real.log 2 +
                (n : ℝ) * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
                  Real.negMulLog (sharpEps n) +
                  (Fintype.card Y : ℝ) * (4 * ((Fintype.card X : ℝ) * sharpEps n) *
                    Real.log ((Fintype.card Y : ℝ) + 2) +
                    3 * Real.negMulLog ((Fintype.card X : ℝ) * sharpEps n))) / Real.log 2))) := by
        simp only [η, Nat.ne_of_gt hn1, ite_false]
        field_simp
        ring
      rw [hη_eq]
      linarith
    have hcap : typeMutualInfo W hn1 x₀ ≤ infoCapacity W :=
      channelMutualInfo_le_infoCapacity (typeInducedMarginal hn1 x₀) W
    linarith
  have hrhs_lim : Filter.Tendsto (fun n : ℕ ↦ infoCapacity W + η n)
      Filter.atTop (nhds (infoCapacity W)) := by
    simpa using (tendsto_const_nhds (x := infoCapacity W)).add hη_lim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hev_bound

private lemma tendsto_sum_univ {ι : Type*} [Fintype ι] (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (hf : ∀ i : ι, Filter.Tendsto (fun k ↦ f k i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i : ι, f k i) Filter.atTop (nhds (∑ i : ι, g i)) := by
  classical
  have hfin : ∀ s : Finset ι,
      Filter.Tendsto (fun k ↦ ∑ i ∈ s, f k i) Filter.atTop (nhds (∑ i ∈ s, g i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i).add ih
  exact hfin Finset.univ

/-- Simplex compactness along empirical type sequences (`eqs. 121–128`): for any sequence of
codewords `x : ∀ n, Fin n → X`, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and
a single-letter input distribution `p : PMF X` such that `typeInducedMarginal` converges
pointwise to `p` and `typeMutualInfo W` converges to `channelMutualInfo p W`. -/
theorem exists_tendsto_typeInducedMarginal [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) (x : ∀ n : ℕ, Fin n → X) :
    ∃ (φ : ℕ → ℕ) (hφ_pos : ∀ k : ℕ, 0 < φ k) (p : PMF X), StrictMono φ ∧
      (∀ a : X, Filter.Tendsto (fun k ↦ (typeInducedMarginal (hφ_pos k) (x (φ k)) a).toReal)
        Filter.atTop (nhds (p a).toReal)) ∧
      Filter.Tendsto (fun k ↦ typeMutualInfo W (hφ_pos k) (x (φ k)))
        Filter.atTop (nhds (channelMutualInfo p W)) := by
  let f : ℕ → (X → ℝ) := fun n a ↦ (typeInducedMarginal (Nat.succ_pos n) (x (n + 1)) a).toReal
  let K : Set (X → ℝ) := Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hfK : ∀ n : ℕ, f n ∈ K := fun n a _ ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (ENNReal.ofReal_one ▸ PMF.coe_le_one _ a)⟩
  obtain ⟨g, hgK, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hfK
  let φ : ℕ → ℕ := fun k ↦ ψ k + 1
  have hφ_pos : ∀ k : ℕ, 0 < φ k := fun k ↦ Nat.succ_pos (ψ k)
  have hφ_mono : StrictMono φ := fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) 1
  have hg_nn : ∀ a : X, 0 ≤ g a := fun a ↦ (hgK a (Set.mem_univ a)).1
  have hg_sum : ∑ a : X, g a = 1 := by
    have hsum_eq : (fun k : ℕ ↦ ∑ a : X, f (ψ k) a) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by
      simpa [f, φ] using (typeInducedMarginal (hφ_pos k) (x (φ k))).sum_toReal_eq_one
    have hlim_sum : Filter.Tendsto (fun k : ℕ ↦ ∑ a : X, f (ψ k) a)
        Filter.atTop (nhds (∑ a : X, g a)) :=
      tendsto_sum_univ (fun k a ↦ f (ψ k) a) g fun a ↦
        (continuous_apply a).continuousAt.tendsto.comp hψ_lim
    rw [hsum_eq] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  let p : PMF X := PMF.ofFintype (fun a ↦ ENNReal.ofReal (g a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hg_nn a, hg_sum, ENNReal.ofReal_one])
  have hp_apply : ∀ a : X, (p a).toReal = g a := fun a ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hg_nn a)]
  have hpt : ∀ a : X, Filter.Tendsto
      (fun k ↦ (typeInducedMarginal (hφ_pos k) (x (φ k)) a).toReal)
      Filter.atTop (nhds (p a).toReal) := fun a ↦ by
    rw [hp_apply]
    exact (continuous_apply a).continuousAt.tendsto.comp hψ_lim
  refine ⟨φ, hφ_pos, p, hφ_mono, hpt, ?_⟩
  have hout : ∀ b : Y, Filter.Tendsto
      (fun k ↦ (typeInducedOutputPMF W (hφ_pos k) (x (φ k)) b).toReal)
      Filter.atTop (nhds (channelOutputPMF p W b).toReal) := fun b ↦ by
    simp_rw [toReal_typeInducedOutputPMF_apply, toReal_channelOutputPMF_apply]
    exact tendsto_sum_univ (fun k a ↦ ((symbolCount a (x (φ k)) : ℝ) / ((φ k : ℕ) : ℝ)) *
      (W a b).toReal) (fun a ↦ (p a).toReal * (W a b).toReal) fun a ↦ by
      have h1 : (fun k ↦ ((symbolCount a (x (φ k)) : ℝ) / ((φ k : ℕ) : ℝ)) * (W a b).toReal) =
          fun k ↦ (typeInducedMarginal (hφ_pos k) (x (φ k)) a).toReal * (W a b).toReal :=
        funext fun k ↦ by rw [typeInducedMarginal_apply]
      rw [h1]
      exact (hpt a).mul_const (W a b).toReal
  have hH_out : Filter.Tendsto
      (fun k ↦ typeOutputEntropy W (hφ_pos k) (x (φ k)))
      Filter.atTop (nhds (pmfShannonEntropyReal (channelOutputPMF p W) / Real.log 2)) := by
    simp_rw [typeOutputEntropy_def, pmfShannonEntropyReal_def]
    exact (tendsto_sum_univ
      (fun k b ↦ Real.negMulLog (typeInducedOutputPMF W (hφ_pos k) (x (φ k)) b).toReal)
      (fun b ↦ Real.negMulLog (channelOutputPMF p W b).toReal)
      fun b ↦ Real.continuous_negMulLog.continuousAt.tendsto.comp (hout b)).div_const (Real.log 2)
  have hH_cond : Filter.Tendsto
      (fun k ↦ typeCondEntropy W (hφ_pos k) (x (φ k)))
      Filter.atTop
      (nhds ((∑ a : X, (p a).toReal * pmfShannonEntropyReal (W a)) / Real.log 2)) := by
    simp_rw [typeCondEntropy_def]
    refine (tendsto_sum_univ
      (fun k a ↦ ((symbolCount a (x (φ k)) : ℝ) / ((φ k : ℕ) : ℝ)) * pmfShannonEntropyReal (W a))
      (fun a ↦ (p a).toReal * pmfShannonEntropyReal (W a)) fun a ↦ ?_).div_const (Real.log 2)
    have h1 : (fun k ↦ ((symbolCount a (x (φ k)) : ℝ) / ((φ k : ℕ) : ℝ)) *
        pmfShannonEntropyReal (W a)) =
        fun k ↦ (typeInducedMarginal (hφ_pos k) (x (φ k)) a).toReal *
          pmfShannonEntropyReal (W a) := funext fun k ↦ by
      rw [typeInducedMarginal_apply]
    rw [h1]
    exact (hpt a).mul_const _
  simp_rw [typeMutualInfo_eq_sub]
  rw [channelMutualInfo_def, sub_div]
  exact hH_out.sub hH_cond

/-- Operational maximum-error capacity of a point-to-point discrete memoryless channel equals
its single-letter information capacity (`operationalMaxCapacity W = infoCapacity W`), combining
the Section 3 typicality sphere-packing converse with Shannon's random-coding theorem. -/
theorem operationalMaxCapacity_eq_infoCapacity_section3 [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : operationalMaxCapacity W = infoCapacity W := by
  refine le_antisymm ?_ ?_
  · rw [operationalMaxCapacity_def]
    refine csSup_le ⟨0, isAchievableMaxRate_zero W⟩ fun R hR ↦ ?_
    obtain ⟨_, M, C, hM, herr⟩ := hR
    exact le_infoCapacity_of_tendsto_maxBlockError_typicality W
      ((eventually_ge_atTop 1).mono fun n hn ↦ hM n hn) herr
  · rw [operationalMaxCapacity_def]
    by_cases h0 : infoCapacity W ≤ 0
    · exact h0.trans (le_csSup (bddAbove_isAchievableMaxRate W) (isAchievableMaxRate_zero W))
    · push Not at h0
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let R : ℝ := max 0 (infoCapacity W - ε / 2)
      have hR0 : 0 ≤ R := le_max_left 0 _
      have hR_lt : R < infoCapacity W := max_lt h0 (by linarith)
      have hach := isAchievableMaxRate_of_lt_infoCapacity hR0 hR_lt
      have hle := le_csSup (bddAbove_isAchievableMaxRate W) hach
      linarith [le_max_right 0 (infoCapacity W - ε / 2)]

end SpherePackingConverse

end Papers.arxiv_2609_15709

end
