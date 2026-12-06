module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Surace, "Reconstruction of finite
   Quasi-Probability and Probability from Principles: The Role of Syntactic Locality",
   arXiv:2602.12334 (v1), https://arxiv.org/abs/2602.12334v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12334.SemanticFrames

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Probabilities, Conditional Quasi-Probabilities, and Classical Probabilities

This module formalizes Sections VII–IX (and Appendices B.5–B.6 and F) of Jacopo Surace,
*Reconstruction of finite Quasi-Probability and Probability from Principles: The Role of Syntactic
Locality* (`arXiv:2602.12334v1`):

1. **Semantic dimension `1` and rational quasi-probabilities (`IsQuasiProbability`)**:
   - Rational proportionality of all values of a valuation in semantic dimension `1`
     (`exists_rat_mul_of_semanticDim_eq_one`).
   - Collapse of `a`-function gauge freedom to scalar multiplication in semantic dimension `≤ 1`
     and exact dimension `1` (`exists_smul_of_semanticDim_le_one`,
     `existsUnique_smul_of_semanticDim_eq_one`, `existsUnique_smul_of_semanticDim_eq_one_exact`).
   - Rational quasi-probabilities `IsQuasiProbability`, equivalence with the atomic-sum and
     normalisation-or-zero formulation (`isQuasiProbability_iff_atomic_sum`), the
     semantic-dimension bound `IsQuasiProbability.semanticDim_le_one`, canonical normalisation at
     `⊤` when `R ⊤ ≠ 0` (`exists_canonical_quasiProbability`), and impossibility of reparametrising
     `R ⊤ = 0` to `1` (`not_exists_aFunction_top_one_of_top_zero`).
2. **Conditional quasi-probabilities, rules of total quasi-probability, and Generalised Bayes'
   theorem (`relQuasiProb`, `condQuasiProb`)**:
   - Two-experiment four-atom example (`example1QuasiProb`) illustrating vanishing marginal
     `example1QuasiProb (eventA 0) = 0`, breakdown of naive ratio conditioning, and explicit
     well-defined conditional values (`example1QuasiProb_defined_conditionals`).
   - Relative quasi-probabilities `relQuasiProb` and conditional quasi-probabilities
     `condQuasiProb`, stability and synchronisation when `Q t ≠ 0`
     (`relQuasiProb_isQuasiProbability`, `relQuasiProb_synchronised`).
   - Rule of total quasi-probability across the stable, mixed, and invariant sub-universe regimes
     (`rule_total_quasi_prob`, `mixed_rule_total_quasi_prob`, `invariant_rule_total_quasi_prob`)
     together with their two-experiment `ABUniverse` instantiations (`example_rtp1_AB`,
     `example_rtp2_AB`, `example_rtp3_AB`).
   - Generalised Bayes' theorem for quasi-probabilities across the stable, mixed, and invariant
     regimes (`bayes_quasi_stable`, `bayes_quasi_stable_AB`, `bayes_quasi_mixed`,
     `bayes_quasi_mixed_AB`, `example1QuasiProb_bayes_mixed_witness`, `bayes_quasi_invariant`,
     `bayes_quasi_invariant_AB`).
3. **Classical probability functions (`IsProbabilityFunction`, `relProb`, `condProb`)**:
   - Non-negative rational quasi-probabilities `IsProbabilityFunction`, reality of values
     (`IsProbabilityFunction.im_zero`), downward propagation of zero probability
     (`IsProbabilityFunction.eq_zero_of_le`), monotonicity (`IsProbabilityFunction.monotone`), and
     the monotonicity characterisation among quasi-probabilities
     (`isProbabilityFunction_iff_monotone`).
   - Unconditional stability of relative probabilities `relProb` under relativisation for both
     `P t ≠ 0` and `P t = 0` (`relProb_isProbabilityFunction`).
   - Classical rule of total probability (`rule_total_prob`), localisation equivalence classes
     (`condProb_eq_relProb_of_le`, `condEquiv`, `condEquiv_equivalence`,
     `condProb_congr_condEquiv`, and the four-class decomposition on `ABUniverse`), and the
     uniform distribution witness (`uniformABProb`, `uniformABProb_witness`).

## Main declarations

- `Papers.arxiv_2602_12334.exists_rat_mul_of_semanticDim_eq_one`
- `Papers.arxiv_2602_12334.exists_smul_of_semanticDim_le_one`
- `Papers.arxiv_2602_12334.existsUnique_smul_of_semanticDim_eq_one`
- `Papers.arxiv_2602_12334.existsUnique_smul_of_semanticDim_eq_one_exact`
- `Papers.arxiv_2602_12334.IsQuasiProbability`
- `Papers.arxiv_2602_12334.isQuasiProbability_iff_atomic_sum`
- `Papers.arxiv_2602_12334.IsQuasiProbability.semanticDim_le_one`
- `Papers.arxiv_2602_12334.exists_canonical_quasiProbability`
- `Papers.arxiv_2602_12334.not_exists_aFunction_top_one_of_top_zero`
- `Papers.arxiv_2602_12334.example1QuasiProb`
- `Papers.arxiv_2602_12334.relQuasiProb`
- `Papers.arxiv_2602_12334.condQuasiProb`
- `Papers.arxiv_2602_12334.example1QuasiProb_defined_conditionals`
- `Papers.arxiv_2602_12334.relQuasiProb_isQuasiProbability`
- `Papers.arxiv_2602_12334.relQuasiProb_synchronised`
- `Papers.arxiv_2602_12334.rule_total_quasi_prob`
- `Papers.arxiv_2602_12334.example_rtp1_AB`
- `Papers.arxiv_2602_12334.mixed_rule_total_quasi_prob`
- `Papers.arxiv_2602_12334.example_rtp2_AB`
- `Papers.arxiv_2602_12334.invariant_rule_total_quasi_prob`
- `Papers.arxiv_2602_12334.example_rtp3_AB`
- `Papers.arxiv_2602_12334.bayes_quasi_stable`
- `Papers.arxiv_2602_12334.bayes_quasi_stable_AB`
- `Papers.arxiv_2602_12334.bayes_quasi_mixed`
- `Papers.arxiv_2602_12334.bayes_quasi_mixed_AB`
- `Papers.arxiv_2602_12334.example1QuasiProb_bayes_mixed_witness`
- `Papers.arxiv_2602_12334.bayes_quasi_invariant`
- `Papers.arxiv_2602_12334.bayes_quasi_invariant_AB`
- `Papers.arxiv_2602_12334.IsProbabilityFunction`
- `Papers.arxiv_2602_12334.IsProbabilityFunction.im_zero`
- `Papers.arxiv_2602_12334.exists_probabilityFunction_of_same_sign`
- `Papers.arxiv_2602_12334.IsProbabilityFunction.eq_zero_of_le`
- `Papers.arxiv_2602_12334.IsProbabilityFunction.monotone`
- `Papers.arxiv_2602_12334.isProbabilityFunction_iff_monotone`
- `Papers.arxiv_2602_12334.relProb`
- `Papers.arxiv_2602_12334.condProb`
- `Papers.arxiv_2602_12334.relProb_isProbabilityFunction`
- `Papers.arxiv_2602_12334.rule_total_prob`
- `Papers.arxiv_2602_12334.condProb_eq_relProb_of_le`
- `Papers.arxiv_2602_12334.condEquiv`
- `Papers.arxiv_2602_12334.condEquiv_equivalence`
- `Papers.arxiv_2602_12334.condProb_congr_condEquiv`
- `Papers.arxiv_2602_12334.condEquiv_eventA_zero_classes`
- `Papers.arxiv_2602_12334.uniformABProb`
- `Papers.arxiv_2602_12334.uniformABProb_witness`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section VII (`Quasi-probabilities`, lines 1139–1237) and Appendices B.5–B.6 (lines 2728–2790):
    - Lemma 5 (lines 1149–1158; proof, lines 2728–2765):
      `exists_rat_mul_of_semanticDim_eq_one`.
    - Lemma 6 (lines 1164–1172; proof, lines 2767–2797):
      `exists_smul_of_semanticDim_le_one`, `existsUnique_smul_of_semanticDim_eq_one`,
      `existsUnique_smul_of_semanticDim_eq_one_exact`.
    - Definition 7 (lines 1200–1220) and canonical normalisation (lines 1181–1233):
      `IsQuasiProbability`, `isQuasiProbability_iff_atomic_sum`,
      `IsQuasiProbability.semanticDim_le_one`, `exists_canonical_quasiProbability`,
      `not_exists_aFunction_top_one_of_top_zero`.
  - Section VIII (`Conditional quasi-probabilities`, lines 1238–1511):
    - Section VIII.A Example 1 (lines 1253–1279): `example1QuasiProb`, evaluation lemmas, and
      `example1QuasiProb_defined_conditionals`.
    - Section VIII.B Definition 8 (line 1297) and Definition 9 (line 1309):
      `relQuasiProb`, `condQuasiProb`, `relQuasiProb_isQuasiProbability`,
      `relQuasiProb_synchronised`.
    - Section VIII.C Proposition 2 (line 1350), Example 2, Case 2, Example 3,
      Case 3, and Example 4 (lines 1361–1422):
      `rule_total_quasi_prob`, `example_rtp1_AB`, `mixed_rule_total_quasi_prob`,
      `example_rtp2_AB`, `invariant_rule_total_quasi_prob`, `example_rtp3_AB`.
    - Section VIII.D Generalised Bayes' Theorem for Quasi-probabilities Cases 1–3 (lines
      1431–1507): `bayes_quasi_stable`, `bayes_quasi_stable_AB`, `bayes_quasi_mixed`,
      `bayes_quasi_mixed_AB`, `example1QuasiProb_bayes_mixed_witness`, `bayes_quasi_invariant`,
      `bayes_quasi_invariant_AB`.
  - Section IX (`Classical Probability`, lines 1512–1642), Figure 12 (line 3065),
    and Appendix F (line 3198):
    - Definition 10 (`Probability function`, line 1529) and same-sign normalisation (lines
      1519, 1527): `IsProbabilityFunction`, `IsProbabilityFunction.im_zero`,
      `exists_probabilityFunction_of_same_sign`, `IsProbabilityFunction.eq_zero_of_le`,
      `IsProbabilityFunction.monotone`, `isProbabilityFunction_iff_monotone`.
    - Definition 11 (line 1541) and stability under relativisation (lines 1538–1563):
      `relProb`, `condProb`, `relProb_isProbabilityFunction`.
    - Proposition 3 (line 1583): `rule_total_prob`, `uniformABProb`,
      `uniformABProb_witness`.
    - Section IX.C and Figure 12 (lines 1606–1616, 3065):
      `condProb_eq_relProb_of_le`, `condEquiv`, `condEquiv_equivalence`,
      `condProb_congr_condEquiv`, `condEquiv_eventA_zero_classes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12334

universe u

/-! ### Semantic dimension 1 and quasi-probabilities -/

section QuasiProbabilities

private lemma isAFunction_mul_left {c : ℂ} (hc : c ≠ 0) :
    IsAFunction (fun z : ℂ ↦ c * z) := by
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ c⁻¹ * z, ?_, ?_⟩,
    fun x y ↦ mul_add c x y⟩
  · intro z
    exact inv_mul_cancel_left₀ hc z
  · intro z
    exact mul_inv_cancel_left₀ hc z

private lemma span_range_eq_bot_iff {L : Type u} (R : L → ℂ) :
    Submodule.span ℚ (Set.range R) = ⊥ ↔ ∀ s : L, R s = 0 := by
  rw [Submodule.span_eq_bot]
  constructor
  · intro h s
    exact h (R s) (Set.mem_range_self s)
  · rintro h _ ⟨s, rfl⟩
    exact h s

private lemma semanticDim_eq_one_of_le_one_of_ne_zero {L : Type u} [Finite L] {R : L → ℂ}
    (hdim : semanticDim L R ≤ 1) {s_hat : L} (hs_hat : R s_hat ≠ 0) :
    semanticDim L R = 1 := by
  have _ : FiniteDimensional ℚ (Submodule.span ℚ (Set.range R)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range R)
  have hne : semanticDim L R ≠ 0 := by
    intro h0
    rw [semanticDim_def, Submodule.finrank_eq_zero, span_range_eq_bot_iff] at h0
    exact hs_hat (h0 s_hat)
  omega

/-- In semantic dimension `1`, every value `R s` is a rational multiple of any fixed nonzero
value `R s_hat`. -/
theorem exists_rat_mul_of_semanticDim_eq_one {L : Type u} [Finite L] {R : L → ℂ}
    (hdim : semanticDim L R = 1) {s_hat : L} (hs_hat : R s_hat ≠ 0) (s : L) :
    ∃ q : ℚ, R s = (q : ℂ) * R s_hat := by
  obtain ⟨F, hF⟩ := exists_semanticFrame R
  have hcard : F.card = 1 := hF.card_eq_semanticDim.trans hdim
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
  have hspan : Submodule.span ℚ (R '' (F : Set L)) = Submodule.span ℚ (Set.range R) :=
    ((isSemanticFrame_iff_span R F).mp hF).2
  have himg : R '' (F : Set L) = {R t} := by
    rw [ht]
    simp
  have hspan_t : Submodule.span ℚ (Set.range R) = Submodule.span ℚ {R t} := by
    rw [← hspan, himg]
  have hs_mem : R s ∈ Submodule.span ℚ {R t} := by
    rw [← hspan_t]
    exact Submodule.subset_span (Set.mem_range_self s)
  have hhat_mem : R s_hat ∈ Submodule.span ℚ {R t} := by
    rw [← hspan_t]
    exact Submodule.subset_span (Set.mem_range_self s_hat)
  obtain ⟨qs, hqs⟩ := Submodule.mem_span_singleton.mp hs_mem
  obtain ⟨qhat, hqhat⟩ := Submodule.mem_span_singleton.mp hhat_mem
  have hqs' : (qs : ℂ) * R t = R s := by rwa [Rat.smul_def] at hqs
  have hqhat' : (qhat : ℂ) * R t = R s_hat := by rwa [Rat.smul_def] at hqhat
  have hqhat_ne : (qhat : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hqhat'
    exact hs_hat hqhat'.symm
  refine ⟨qs / qhat, ?_⟩
  calc
    R s = (qs : ℂ) * R t := hqs'.symm
    _ = ((qs : ℂ) / (qhat : ℂ)) * ((qhat : ℂ) * R t) := by
      field_simp [hqhat_ne]
    _ = ((qs / qhat : ℚ) : ℂ) * R s_hat := by
      rw [hqhat', Rat.cast_div]

/-- In semantic dimension at most `1`, every `a`-function acts on `Set.range R` as multiplication
by a single complex scalar `α`. -/
theorem exists_smul_of_semanticDim_le_one {L : Type u} [Finite L] {R : L → ℂ}
    (hdim : semanticDim L R ≤ 1) {a : ℂ → ℂ} (ha : IsAFunction a) :
    ∃ α : ℂ, ∀ s : L, a (R s) = α * R s := by
  by_cases hzero : ∀ s : L, R s = 0
  · refine ⟨0, fun s ↦ ?_⟩
    rw [hzero s, ha.map_zero, zero_mul]
  · push Not at hzero
    obtain ⟨s_hat, hs_hat⟩ := hzero
    have hdim1 : semanticDim L R = 1 := semanticDim_eq_one_of_le_one_of_ne_zero hdim hs_hat
    refine ⟨a (R s_hat) / R s_hat, fun s ↦ ?_⟩
    obtain ⟨q, hq⟩ := exists_rat_mul_of_semanticDim_eq_one hdim1 hs_hat s
    calc
      a (R s) = a ((q : ℂ) * R s_hat) := by rw [hq]
      _ = (q : ℂ) * a (R s_hat) := ha.qLinear q (R s_hat)
      _ = (q : ℂ) * (a (R s_hat) / R s_hat * R s_hat) := by rw [div_mul_cancel₀ _ hs_hat]
      _ = (a (R s_hat) / R s_hat) * ((q : ℂ) * R s_hat) := by ring
      _ = (a (R s_hat) / R s_hat) * R s := by rw [← hq]

/-- In semantic dimension `1` (witnessed by `semanticDim L R ≤ 1` and a nonzero value `R s_hat`),
the scalar multiplier `α` representing an `a`-function on `Set.range R` is unique. -/
theorem existsUnique_smul_of_semanticDim_eq_one {L : Type u} [Finite L] {R : L → ℂ}
    (hdim : semanticDim L R ≤ 1) {s_hat : L} (hs_hat : R s_hat ≠ 0)
    {a : ℂ → ℂ} (ha : IsAFunction a) :
    ∃! α : ℂ, ∀ s : L, a (R s) = α * R s := by
  obtain ⟨α, hα⟩ := exists_smul_of_semanticDim_le_one hdim ha
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  have h1 : β * R s_hat = α * R s_hat := (hβ s_hat).symm.trans (hα s_hat)
  exact mul_right_cancel₀ hs_hat h1

/-- Lemma 6 (`main.tex:1164–1172`): in exact semantic
dimension `1`, every `a`-function acts on `Set.range R` by a unique scalar multiplier `α`. -/
theorem existsUnique_smul_of_semanticDim_eq_one_exact {L : Type u} [Finite L] {R : L → ℂ}
    (hdim : semanticDim L R = 1) {a : ℂ → ℂ} (ha : IsAFunction a) :
    ∃! α : ℂ, ∀ s : L, a (R s) = α * R s := by
  have hne : ∃ s_hat : L, R s_hat ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have _ : FiniteDimensional ℚ (Submodule.span ℚ (Set.range R)) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range R)
    have h0 : semanticDim L R = 0 := by
      rw [semanticDim_def, Submodule.finrank_eq_zero, span_range_eq_bot_iff]
      exact hzero
    omega
  obtain ⟨s_hat, hs_hat⟩ := hne
  exact existsUnique_smul_of_semanticDim_eq_one hdim.le hs_hat ha

/-- A rational quasi-probability function on a Boolean algebra `L`: a rational-valued
pre-probability that is either normalised (`Q ⊤ = 1`) or identically zero (`∀ s, Q s = 0`). -/
@[expose]
def IsQuasiProbability (L : Type u) [BooleanAlgebra L] (Q : L → ℂ) : Prop :=
  IsPreProbability L Q ∧ (∀ s : L, ∃ q : ℚ, Q s = (q : ℂ)) ∧ (Q ⊤ = 1 ∨ ∀ s : L, Q s = 0)

/-- On any finite Boolean algebra `L`, `IsQuasiProbability L Q` is equivalent to rational-valuedness
together with atomic-join additivity, the complement rule, and atomic sum `1` or identical
vanishing. -/
theorem isQuasiProbability_iff_atomic_sum {L : Type u} [BooleanAlgebra L] [Finite L] (Q : L → ℂ) :
    IsQuasiProbability L Q ↔
      (∀ s : L, ∃ q : ℚ, Q s = (q : ℂ)) ∧
      (∀ I : Finset {a : L // IsAtom a}, Q (I.sup Subtype.val) = ∑ a ∈ I, Q a.1) ∧
      (∀ s : L, Q sᶜ = Q ⊤ - Q s) ∧
      (let _ := Fintype.ofFinite {a : L // IsAtom a}
       (∑ a : {a : L // IsAtom a}, Q a.1 = 1) ∨ (∀ s : L, Q s = 0)) := by
  let _ := Fintype.ofFinite {a : L // IsAtom a}
  have huniv_eq :
      (Finset.univ : Finset {a : L // IsAtom a}) = BooleanAlgebra.atomsBelow (⊤ : L) := by
    ext a
    simp
  have htop_sup : (Finset.univ : Finset {a : L // IsAtom a}).sup Subtype.val = ⊤ := by
    rw [huniv_eq]
    exact BooleanAlgebra.sup_atomsBelow (⊤ : L)
  refine ⟨fun ⟨hpre, hrat, hnorm⟩ ↦ ⟨hrat, hpre.map_sup_atoms, hpre.map_compl, ?_⟩,
    fun ⟨hrat, hsup, hcompl, hnorm⟩ ↦ ⟨⟨hsup, ?_, hcompl⟩, hrat, ?_⟩⟩
  · refine hnorm.imp (fun htop ↦ ?_) id
    rw [← hpre.map_sup_atoms Finset.univ, htop_sup, htop]
  · simpa using hsup ∅
  · refine hnorm.imp (fun hsum ↦ ?_) id
    rw [← htop_sup, hsup Finset.univ, hsum]

/-- Every quasi-probability on a Boolean universe has semantic dimension at most `1`. -/
theorem IsQuasiProbability.semanticDim_le_one {L : Type u} [BooleanAlgebra L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) :
    semanticDim L Q ≤ 1 := by
  have _ : FiniteDimensional ℚ (Submodule.span ℚ ({(1 : ℂ)} : Set ℂ)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton 1)
  have hsub : Submodule.span ℚ (Set.range Q) ≤ Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨q, hq⟩ := hQ.2.1 s
    rw [hq]
    refine Submodule.mem_span_singleton.mpr ⟨q, ?_⟩
    rw [Rat.smul_def, mul_one]
  have hfin : Module.finrank ℚ (Submodule.span ℚ ({(1 : ℂ)} : Set ℂ)) = 1 :=
    finrank_span_singleton one_ne_zero
  exact (Submodule.finrank_mono hsub).trans_eq hfin

/-- A normalised quasi-probability (`Q ⊤ = 1`) has semantic dimension equal to `1`. -/
theorem IsQuasiProbability.semanticDim_eq_one_of_top_eq_one {L : Type u} [BooleanAlgebra L]
    [Finite L] {Q : L → ℂ} (hQ : IsQuasiProbability L Q) (htop : Q ⊤ = 1) :
    semanticDim L Q = 1 :=
  semanticDim_eq_one_of_le_one_of_ne_zero hQ.semanticDim_le_one (by rw [htop]; exact one_ne_zero)

/-- An identically zero function on a finite universe has semantic dimension `0`. -/
theorem IsQuasiProbability.semanticDim_eq_zero_of_all_zero {L : Type u}
    [Finite L] {Q : L → ℂ} (hzero : ∀ s : L, Q s = 0) :
    semanticDim L Q = 0 := by
  have _ : FiniteDimensional ℚ (Submodule.span ℚ (Set.range Q)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range Q)
  rw [semanticDim_def, Submodule.finrank_eq_zero, span_range_eq_bot_iff]
  exact hzero

/-- Canonical normalisation in semantic dimension `≤ 1`: when `R ⊤ ≠ 0`, rescaling by `(R ⊤)⁻¹`
produces a unique canonical quasi-probability representation `a ∘ R` with `(a ∘ R) ⊤ = 1`. -/
theorem exists_canonical_quasiProbability {L : Type u} [BooleanAlgebra L] [Finite L]
    {R : L → ℂ} (hR : IsPreProbability L R) (hdim : semanticDim L R ≤ 1) (htop : R ⊤ ≠ 0) :
    let a : ℂ → ℂ := fun z ↦ (R ⊤)⁻¹ * z
    IsAFunction a ∧ IsQuasiProbability L (a ∘ R) ∧ (a ∘ R) ⊤ = 1 ∧
      ∀ a' : ℂ → ℂ, IsAFunction a' → IsQuasiProbability L (a' ∘ R) → (a' ∘ R) ⊤ = 1 →
        ∀ z ∈ Set.range R, a' z = a z := by
  intro a
  have ha : IsAFunction a := isAFunction_mul_left (inv_ne_zero htop)
  have hdim1 : semanticDim L R = 1 := semanticDim_eq_one_of_le_one_of_ne_zero hdim htop
  have htop_one : (a ∘ R) ⊤ = 1 := inv_mul_cancel₀ htop
  have hrat : ∀ s : L, ∃ q : ℚ, (a ∘ R) s = (q : ℂ) := by
    intro s
    obtain ⟨q, hq⟩ := exists_rat_mul_of_semanticDim_eq_one hdim1 htop s
    refine ⟨q, ?_⟩
    dsimp only [a, Function.comp_apply]
    rw [hq, ← mul_assoc, mul_comm (R ⊤)⁻¹ (q : ℂ), mul_assoc, inv_mul_cancel₀ htop, mul_one]
  refine ⟨ha, ⟨hR.comp_aFunction ha, hrat, Or.inl htop_one⟩, htop_one, ?_⟩
  rintro a' ha' _ htop' _ ⟨s, rfl⟩
  obtain ⟨α', hα', _⟩ := existsUnique_smul_of_semanticDim_eq_one hdim htop ha'
  have htop_eq : α' * R ⊤ = 1 := (hα' ⊤).symm.trans htop'
  have hα'_eq : α' = (R ⊤)⁻¹ := (mul_eq_one_iff_eq_inv₀ htop).mp htop_eq
  rw [hα' s, hα'_eq]

/-- If `R ⊤ = 0`, no `a`-function can reparametrise `R` so that `(a ∘ R) ⊤ = 1`. -/
theorem not_exists_aFunction_top_one_of_top_zero {L : Type u} [BooleanAlgebra L]
    {R : L → ℂ} (htop : R ⊤ = 0) :
    ¬ ∃ a : ℂ → ℂ, IsAFunction a ∧ (a ∘ R) ⊤ = 1 := by
  rintro ⟨a, ha, h1⟩
  simp only [Function.comp_apply, htop, ha.map_zero] at h1
  exact zero_ne_one h1

/-- Normalised quasi-probabilities have no residual `a`-function gauge freedom: any `a`-function
preserving `Q ⊤ = 1` fixes `Q` pointwise. -/
theorem eq_of_isQuasiProbability_of_aFunction_top_one {L : Type u} [BooleanAlgebra L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) (htop : Q ⊤ = 1)
    {a : ℂ → ℂ} (ha : IsAFunction a) (hatop : (a ∘ Q) ⊤ = 1) (s : L) :
    (a ∘ Q) s = Q s := by
  obtain ⟨q, hq⟩ := hQ.2.1 s
  have ha1 : a 1 = 1 := by
    simpa only [Function.comp_apply, htop] using hatop
  dsimp only [Function.comp_apply]
  rw [hq, ← mul_one (q : ℂ), ha.qLinear q 1, ha1]

end QuasiProbabilities

/-! ### Conditional quasi-probabilities, rules of total quasi-probability, and Bayes -/

section ConditionalQuasiProbabilities

/-- Rational atomic weight function on `Fin 2 × Fin 2` for the two-experiment vanishing-marginal
quasi-probability example. -/
@[expose]
def example1RatWeight (p : Fin 2 × Fin 2) : ℚ :=
  if p.1 = 0 then
    if p.2 = 0 then 3 / 10 else -(3 / 10)
  else
    if p.2 = 0 then 6 / 10 else 4 / 10

/-- Complex atomic weight function on `Fin 2 × Fin 2` for the two-experiment vanishing-marginal
quasi-probability example. -/
@[expose]
noncomputable def example1Weight (p : Fin 2 × Fin 2) : ℂ :=
  (example1RatWeight p : ℂ)

/-- Two-experiment four-atom quasi-probability distribution with atomic weights
`(0, 0) ↦ 3 / 10`, `(0, 1) ↦ -3 / 10`, `(1, 0) ↦ 6 / 10`, `(1, 1) ↦ 4 / 10`. -/
@[expose]
noncomputable def example1QuasiProb (s : ABUniverse) : ℂ :=
  ∑ p ∈ s, example1Weight p

lemma example1QuasiProb_def (s : ABUniverse) :
    example1QuasiProb s = ∑ p ∈ s, example1Weight p := rfl

private lemma example1QuasiProb_eq_ratCast (s : ABUniverse) :
    example1QuasiProb s = ((∑ p ∈ s, example1RatWeight p : ℚ) : ℂ) := by
  simp only [example1QuasiProb_def, example1Weight, Rat.cast_sum]

/-- `example1QuasiProb` is a valid quasi-probability on `ABUniverse`. -/
theorem example1QuasiProb_isQuasiProbability :
    IsQuasiProbability ABUniverse example1QuasiProb := by
  have hadd : IsAdditiveValuation ABUniverse example1QuasiProb := by
    refine ⟨by simp [example1QuasiProb_def], fun {s t} hst ↦ ?_⟩
    exact Finset.sum_union hst
  have htop : example1QuasiProb ⊤ = 1 := by
    rw [example1QuasiProb_eq_ratCast]
    have hsum : (∑ p ∈ (⊤ : ABUniverse), example1RatWeight p) = 1 := by
      rw [Finset.top_eq_univ, Fintype.sum_prod_type]
      simp [example1RatWeight]
      norm_num
    rw [hsum, Rat.cast_one]
  exact ⟨hadd.isPreProbability, fun s ↦ ⟨∑ p ∈ s, example1RatWeight p,
    example1QuasiProb_eq_ratCast s⟩, Or.inl htop⟩

@[simp]
theorem example1QuasiProb_abAtom_zero_zero :
    example1QuasiProb (abAtom 0 0) = 3 / 10 := by
  simp [example1QuasiProb_def, abAtom_def, example1Weight, example1RatWeight]

@[simp]
theorem example1QuasiProb_abAtom_zero_one :
    example1QuasiProb (abAtom 0 1) = -(3 / 10) := by
  simp [example1QuasiProb_def, abAtom_def, example1Weight, example1RatWeight]

@[simp]
theorem example1QuasiProb_abAtom_one_zero :
    example1QuasiProb (abAtom 1 0) = 6 / 10 := by
  simp [example1QuasiProb_def, abAtom_def, example1Weight, example1RatWeight]

@[simp]
theorem example1QuasiProb_abAtom_one_one :
    example1QuasiProb (abAtom 1 1) = 4 / 10 := by
  simp [example1QuasiProb_def, abAtom_def, example1Weight, example1RatWeight]

@[simp]
theorem example1QuasiProb_eventA_zero :
    example1QuasiProb (eventA 0) = 0 := by
  have hdisj : Disjoint (abAtom 0 0) (abAtom 0 1) := by decide
  rw [eventA_zero_eq, example1QuasiProb_isQuasiProbability.1.map_sup_of_disjoint hdisj,
    example1QuasiProb_abAtom_zero_zero, example1QuasiProb_abAtom_zero_one]
  ring

@[simp]
theorem example1QuasiProb_eventA_one :
    example1QuasiProb (eventA 1) = 1 := by
  have hdisj : Disjoint (abAtom 1 0) (abAtom 1 1) := by decide
  rw [eventA_one_eq, example1QuasiProb_isQuasiProbability.1.map_sup_of_disjoint hdisj,
    example1QuasiProb_abAtom_one_zero, example1QuasiProb_abAtom_one_one]
  norm_num

@[simp]
theorem example1QuasiProb_eventB_zero :
    example1QuasiProb (eventB 0) = 9 / 10 := by
  have hdisj : Disjoint (abAtom 0 0) (abAtom 1 0) := by decide
  rw [eventB_zero_eq, example1QuasiProb_isQuasiProbability.1.map_sup_of_disjoint hdisj,
    example1QuasiProb_abAtom_zero_zero, example1QuasiProb_abAtom_one_zero]
  norm_num

@[simp]
theorem example1QuasiProb_eventB_one :
    example1QuasiProb (eventB 1) = 1 / 10 := by
  have hdisj : Disjoint (abAtom 0 1) (abAtom 1 1) := by decide
  rw [eventB_one_eq, example1QuasiProb_isQuasiProbability.1.map_sup_of_disjoint hdisj,
    example1QuasiProb_abAtom_zero_one, example1QuasiProb_abAtom_one_one]
  norm_num

/-- Because `example1QuasiProb (eventA 0) = 0`, no `a`-function can reparametrise the restriction
to `relativeUniverse (eventA 0)` into a normalised quasi-probability. -/
theorem not_exists_aFunction_example1_eventA_zero :
    ¬ ∃ a : ℂ → ℂ, IsAFunction a ∧ a (example1QuasiProb (eventA 0)) = 1 := by
  rintro ⟨a, ha, h1⟩
  rw [example1QuasiProb_eventA_zero, ha.map_zero] at h1
  exact zero_ne_one h1

/-- The relative quasi-probability `Q_t(x) := Q(x) / Q(t)` on `relativeUniverse t`. -/
@[expose]
noncomputable def relQuasiProb {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t : L)
    (x : SyntacticSubuniverse.relativeUniverse t) : ℂ :=
  Q x.1 / Q t

lemma relQuasiProb_def {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t : L)
    (x : SyntacticSubuniverse.relativeUniverse t) :
    relQuasiProb Q t x = Q x.1 / Q t := rfl

@[simp, grind =]
theorem relQuasiProb_apply {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t : L)
    (x : SyntacticSubuniverse.relativeUniverse t) :
    relQuasiProb Q t x = Q x.1 / Q t := rfl

theorem relQuasiProb_bot {L : Type u} [BooleanAlgebra L] {Q : L → ℂ}
    (hQ : IsPreProbability L Q) (t : L) :
    relQuasiProb Q t ⊥ = 0 := by
  simp [hQ.map_bot]

theorem relQuasiProb_top {L : Type u} [BooleanAlgebra L] {Q : L → ℂ} {t : L}
    (ht : Q t ≠ 0) :
    relQuasiProb Q t ⊤ = 1 := by
  simp only [relQuasiProb_def, SyntacticSubuniverse.val_top,
    SyntacticSubuniverse.topElem_relativeUniverse]
  exact div_self ht

/-- The conditional quasi-probability `Q(s | t) := Q_t([s]_t)` of `s` given `t`. -/
@[expose]
noncomputable def condQuasiProb {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t s : L) : ℂ :=
  relQuasiProb Q t (localise t s)

lemma condQuasiProb_def {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t s : L) :
    condQuasiProb Q t s = relQuasiProb Q t (localise t s) := rfl

theorem condQuasiProb_eq_div {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t s : L) :
    condQuasiProb Q t s = Q (s ⊓ t) / Q t := rfl

theorem condQuasiProb_eq_condPreProb {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) (t s : L) :
    condQuasiProb Q t s = condPreProb (relQuasiProb Q t) s := rfl

theorem condQuasiProb_of_le {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) {t s : L} (h : s ≤ t) :
    condQuasiProb Q t s = Q s / Q t := by
  rw [condQuasiProb_eq_div, inf_eq_left.mpr h]

@[simp]
theorem condQuasiProb_self {L : Type u} [BooleanAlgebra L] {Q : L → ℂ} {t : L} (ht : Q t ≠ 0) :
    condQuasiProb Q t t = 1 := by
  rw [condQuasiProb_eq_div, inf_idem, div_self ht]

@[simp]
theorem condQuasiProb_bot {L : Type u} [BooleanAlgebra L] {Q : L → ℂ}
    (hQ : IsPreProbability L Q) (t : L) :
    condQuasiProb Q t ⊥ = 0 := by
  rw [condQuasiProb_eq_div, bot_inf_eq, hQ.map_bot, zero_div]

@[simp]
theorem condQuasiProb_top {L : Type u} [BooleanAlgebra L] {Q : L → ℂ} {t : L} (ht : Q t ≠ 0) :
    condQuasiProb Q t ⊤ = 1 := by
  rw [condQuasiProb_eq_div, top_inf_eq, div_self ht]

/-- Explicit conditional quasi-probabilities of Example 1 (`main.tex:1266–1269`):
`Q(A = 0 | B = 0) = 1/3`, `Q(A = 1 | B = 0) = 2/3`, `Q(B = 0 | A = 1) = 3/5`, and
`Q(B = 1 | A = 1) = 2/5`. -/
theorem example1QuasiProb_defined_conditionals :
    condQuasiProb example1QuasiProb (eventB 0) (eventA 0) = 1 / 3 ∧
    condQuasiProb example1QuasiProb (eventB 0) (eventA 1) = 2 / 3 ∧
    condQuasiProb example1QuasiProb (eventA 1) (eventB 0) = 3 / 5 ∧
    condQuasiProb example1QuasiProb (eventA 1) (eventB 1) = 2 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [condQuasiProb_eq_div, eventA_inf_eventB,
      example1QuasiProb_abAtom_zero_zero, example1QuasiProb_eventB_zero]
    norm_num
  · simp only [condQuasiProb_eq_div, eventA_inf_eventB,
      example1QuasiProb_abAtom_one_zero, example1QuasiProb_eventB_zero]
    norm_num
  · simp only [condQuasiProb_eq_div, inf_comm (eventB 0), eventA_inf_eventB,
      example1QuasiProb_abAtom_one_zero, example1QuasiProb_eventA_one]
    norm_num
  · simp only [condQuasiProb_eq_div, inf_comm (eventB 1), eventA_inf_eventB,
      example1QuasiProb_abAtom_one_one, example1QuasiProb_eventA_one]
    norm_num

/-- Whenever `Q t ≠ 0`, `relQuasiProb Q t` is a normalised quasi-probability on
`relativeUniverse t`. -/
theorem relQuasiProb_isQuasiProbability {L : Type u} [BooleanAlgebra L] [Finite L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) {t : L} (ht : Q t ≠ 0) :
    IsQuasiProbability (SyntacticSubuniverse.relativeUniverse t) (relQuasiProb Q t) ∧
      relQuasiProb Q t ⊤ = 1 := by
  have ha : IsAFunction (fun z : ℂ ↦ (Q t)⁻¹ * z) := isAFunction_mul_left (inv_ne_zero ht)
  have hcomp : relQuasiProb Q t = (fun z : ℂ ↦ (Q t)⁻¹ * z) ∘
      (fun x : SyntacticSubuniverse.relativeUniverse t ↦ Q x.1) := by
    ext x
    dsimp only [relQuasiProb, Function.comp_apply]
    rw [div_eq_inv_mul]
  have hpre : IsPreProbability (SyntacticSubuniverse.relativeUniverse t) (relQuasiProb Q t) := by
    rw [hcomp]
    exact (hQ.1.restrict (SyntacticSubuniverse.relativeUniverse t)).comp_aFunction ha
  have hrat :
      ∀ x : SyntacticSubuniverse.relativeUniverse t, ∃ q : ℚ, relQuasiProb Q t x = (q : ℂ) := by
    intro x
    obtain ⟨qx, hqx⟩ := hQ.2.1 x.1
    obtain ⟨qt, hqt⟩ := hQ.2.1 t
    refine ⟨qx / qt, ?_⟩
    rw [relQuasiProb_def, hqx, hqt, Rat.cast_div]
  have htop : relQuasiProb Q t ⊤ = 1 := relQuasiProb_top ht
  exact ⟨⟨hpre, hrat, Or.inl htop⟩, htop⟩

/-- Whenever `Q t ≠ 0`, `relQuasiProb Q t` is synchronised with `Q` via multiplication by `Q t`. -/
theorem relQuasiProb_synchronised {L : Type u} [BooleanAlgebra L]
    {Q : L → ℂ} {t : L} (ht : Q t ≠ 0) :
    IsSynchronisedWith L Q (SyntacticSubuniverse.relativeUniverse t)
      (relQuasiProb Q t) (fun z ↦ Q t * z) := by
  refine ⟨isAFunction_mul_left ht, fun x ↦ ?_⟩
  exact mul_div_cancel₀ (Q x.1) ht

/-- Rule of total quasi-probability in the stable regime: when `Q (s i) ≠ 0` for every member of a
finite pairwise-disjoint cover `I.sup s = ⊤`, `Q u` decomposes as
`∑ i ∈ I, condQuasiProb Q (s i) u * Q (s i)`. -/
theorem rule_total_quasi_prob {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) {ι : Type*} (I : Finset ι) (s : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint s) (hcover : I.sup s = ⊤)
    (hne : ∀ i ∈ I, Q (s i) ≠ 0) (u : L) :
    Q u = ∑ i ∈ I, condQuasiProb Q (s i) u * Q (s i) := by
  have hpre := rule_total_pre_prob hQ.1 I s hdisj hcover
    (fun i ↦ relQuasiProb Q (s i)) (fun i z ↦ Q (s i) * z)
    (fun i hi ↦ relQuasiProb_synchronised (hne i hi)) u
  rw [hpre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condQuasiProb_eq_condPreProb, mul_comm]

private lemma finset_univ_fin2_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

private lemma finset_univ_fin2_sup {α : Type*} [SemilatticeSup α] [OrderBot α] (f : Fin 2 → α) :
    (Finset.univ : Finset (Fin 2)).sup f = f 0 ⊔ f 1 := by
  rw [finset_univ_fin2_eq, Finset.sup_insert, Finset.sup_singleton]

/-- Rule of total quasi-probability on `ABUniverse` in the stable regime, along the partitions
`{(A = 0), (A = 1)}` and `{(B = 0), (B = 1)}`. -/
theorem example_rtp1_AB {Q : ABUniverse → ℂ} (hQ : IsQuasiProbability ABUniverse Q) :
    (Q (eventA 0) ≠ 0 → Q (eventA 1) ≠ 0 → ∀ ib : Fin 2,
      Q (eventB ib) = condQuasiProb Q (eventA 0) (eventB ib) * Q (eventA 0) +
        condQuasiProb Q (eventA 1) (eventB ib) * Q (eventA 1)) ∧
    (Q (eventB 0) ≠ 0 → Q (eventB 1) ≠ 0 → ∀ ia : Fin 2,
      Q (eventA ia) = condQuasiProb Q (eventB 0) (eventA ia) * Q (eventB 0) +
        condQuasiProb Q (eventB 1) (eventA ia) * Q (eventB 1)) := by
  refine ⟨fun hA0 hA1 ib ↦ ?_, fun hB0 hB1 ia ↦ ?_⟩
  · have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint eventA :=
      fun i _ j _ hij ↦ disjoint_eventA_of_ne hij
    have hcover : (Finset.univ : Finset (Fin 2)).sup eventA = ⊤ := by
      rw [finset_univ_fin2_sup]
      exact sup_eventA
    have h := rule_total_quasi_prob hQ Finset.univ eventA hdisj hcover
      (fun i _ ↦ by fin_cases i <;> assumption) (eventB ib)
    simpa only [Fin.sum_univ_two] using h
  · have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint eventB :=
      fun i _ j _ hij ↦ disjoint_eventB_of_ne hij
    have hcover : (Finset.univ : Finset (Fin 2)).sup eventB = ⊤ := by
      rw [finset_univ_fin2_sup]
      exact sup_eventB
    have h := rule_total_quasi_prob hQ Finset.univ eventB hdisj hcover
      (fun i _ ↦ by fin_cases i <;> assumption) (eventA ia)
    simpa only [Fin.sum_univ_two] using h

private lemma isSynchronisedWith_apply_eq_div_mul {L : Type u} [BooleanAlgebra L] [Finite L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q)
    (t : L) (R_t : SyntacticSubuniverse.relativeUniverse t → ℂ) {a_t : ℂ → ℂ}
    (hsync : IsSynchronisedWith L Q (SyntacticSubuniverse.relativeUniverse t) R_t a_t)
    (s' : SyntacticSubuniverse.relativeUniverse t) (hs' : Q s'.1 ≠ 0) :
    R_t s' ≠ 0 ∧ ∀ x : SyntacticSubuniverse.relativeUniverse t,
      a_t (R_t x) = (Q s'.1 / R_t s') * R_t x := by
  have _ : FiniteDimensional ℚ (Submodule.span ℚ ({(1 : ℂ)} : Set ℂ)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton 1)
  have hsub : Submodule.span ℚ (Set.range (a_t ∘ R_t)) ≤
      Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    dsimp only [Function.comp_apply]
    rw [hsync.2 x]
    obtain ⟨q, hq⟩ := hQ.2.1 x.1
    rw [hq]
    refine Submodule.mem_span_singleton.mpr ⟨q, ?_⟩
    rw [Rat.smul_def, mul_one]
  have hdim_comp : semanticDim (SyntacticSubuniverse.relativeUniverse t) (a_t ∘ R_t) ≤ 1 := by
    rw [semanticDim_def]
    exact (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton one_ne_zero)
  have hdim : semanticDim (SyntacticSubuniverse.relativeUniverse t) R_t ≤ 1 := by
    rwa [← semanticDim_comp_aFunction R_t hsync.1]
  obtain ⟨α, hα⟩ := exists_smul_of_semanticDim_le_one hdim hsync.1
  have hQs' : Q s'.1 = α * R_t s' := (hsync.2 s').symm.trans (hα s')
  have hRs'_ne : R_t s' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQs'
    exact hs' hQs'
  have hα_eq : α = Q s'.1 / R_t s' := by
    rw [hQs', mul_div_cancel_right₀ α hRs'_ne]
  exact ⟨hRs'_ne, fun x ↦ (hα x).trans (by rw [hα_eq])⟩

/-- Mixed rule of total quasi- and pre-probability: when one member `k ∈ I` of a partition carries
a synchronised relative pre-probability `R_k` calibrated at a reference statement `s'_k` with
`Q s'_k.1 ≠ 0` while all other `j ∈ I.erase k` satisfy `Q (s j) ≠ 0`, `Q u` decomposes into the
quasi-probability sum over `I.erase k` plus the calibrated pre-probability term at `k`. -/
theorem mixed_rule_total_quasi_prob {L : Type u} [BooleanAlgebra L] [Finite L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (s : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint s) (hcover : I.sup s = ⊤)
    {k : ι} (hk : k ∈ I) (hne : ∀ j ∈ I, j ≠ k → Q (s j) ≠ 0)
    (R_k : SyntacticSubuniverse.relativeUniverse (s k) → ℂ)
    {a_k : ℂ → ℂ}
    (hsync_k : IsSynchronisedWith L Q (SyntacticSubuniverse.relativeUniverse (s k)) R_k a_k)
    (s'_k : SyntacticSubuniverse.relativeUniverse (s k)) (hs'_k : Q s'_k.1 ≠ 0)
    (u : L) :
    Q u = (∑ j ∈ I.erase k, condQuasiProb Q (s j) u * Q (s j)) +
      condPreProb R_k u * (Q s'_k.1 / R_k s'_k) := by
  classical
  let R_rel : ∀ i : ι, SyntacticSubuniverse.relativeUniverse (s i) → ℂ :=
    fun i ↦ if hik : i = k then hik ▸ R_k else relQuasiProb Q (s i)
  let a : ι → ℂ → ℂ :=
    fun i ↦ if i = k then a_k else fun z ↦ Q (s i) * z
  have hsync : ∀ i ∈ I, IsSynchronisedWith L Q
      (SyntacticSubuniverse.relativeUniverse (s i)) (R_rel i) (a i) := by
    intro i hi
    dsimp only [R_rel, a]
    by_cases hik : i = k
    · subst hik
      simpa using hsync_k
    · split_ifs
      exact relQuasiProb_synchronised (hne i hi hik)
  have hpre := rule_total_pre_prob hQ.1 I s hdisj hcover R_rel a hsync u
  rw [hpre, ← Finset.add_sum_erase I _ hk]
  have hk_term :
      a k (condPreProb (R_rel k) u) = condPreProb R_k u * (Q s'_k.1 / R_k s'_k) := by
    have hRk_eq : R_rel k = R_k := by simp [R_rel]
    have hak_eq : a k = a_k := by simp [a]
    rw [hak_eq, hRk_eq, condPreProb_def,
      (isSynchronisedWith_apply_eq_div_mul hQ (s k) R_k hsync_k s'_k hs'_k).2 (localise (s k) u),
      mul_comm]
  have herase_sum : (∑ j ∈ I.erase k, a j (condPreProb (R_rel j) u)) =
      ∑ j ∈ I.erase k, condQuasiProb Q (s j) u * Q (s j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hRj_eq : R_rel j = relQuasiProb Q (s j) := by simp [R_rel, hjk]
    have haj_eq : a j = fun z ↦ Q (s j) * z := by simp [a, hjk]
    rw [haj_eq, hRj_eq, ← condQuasiProb_eq_condPreProb, mul_comm]
  rw [hk_term, herase_sum, add_comm]

private lemma pairwiseDisjoint_and_sup_eventA :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint eventA ∧
      (Finset.univ : Finset (Fin 2)).sup eventA = ⊤ := by
  refine ⟨fun i _ j _ hij ↦ disjoint_eventA_of_ne hij, ?_⟩
  rw [finset_univ_fin2_sup]
  exact sup_eventA

/-- Mixed rule of total quasi- and pre-probability on `ABUniverse` when `Q (eventA 1) = 0` and
`Q (abAtom 1 1) ≠ 0`, using a synchronised relative pre-probability `R_A1` on
`relativeUniverse (eventA 1)`. -/
theorem example_rtp2_AB {Q : ABUniverse → ℂ} (hQ : IsQuasiProbability ABUniverse Q)
    (hA1 : Q (eventA 1) = 0) (h11 : Q (abAtom 1 1) ≠ 0)
    (R_A1 : SyntacticSubuniverse.relativeUniverse (eventA 1) → ℂ)
    {a_A1 : ℂ → ℂ}
    (hsync_A1 : IsSynchronisedWith ABUniverse Q
      (SyntacticSubuniverse.relativeUniverse (eventA 1)) R_A1 a_A1)
    (ib : Fin 2) :
    Q (eventB ib) = condQuasiProb Q (eventA 0) (eventB ib) * Q (eventA 0) +
      condPreProb R_A1 (eventB ib) * (Q (abAtom 1 1) / condPreProb R_A1 (eventB 1)) := by
  have htop : Q ⊤ = 1 := by
    rcases hQ.2.2 with ht | hz
    · exact ht
    · exact False.elim (h11 (hz (abAtom 1 1)))
  have hA0 : Q (eventA 0) ≠ 0 := by
    have hsum : Q (eventA 0) + Q (eventA 1) = 1 := by
      rw [← hQ.1.map_sup_of_disjoint disjoint_eventA, sup_eventA, htop]
    rw [hA1, add_zero] at hsum
    rw [hsum]
    exact one_ne_zero
  obtain ⟨hdisj, hcover⟩ := pairwiseDisjoint_and_sup_eventA
  let s' : SyntacticSubuniverse.relativeUniverse (eventA 1) := localise (eventA 1) (eventB 1)
  have hs'_val : s'.1 = abAtom 1 1 := by
    dsimp only [s']
    rw [coe_localise, inf_comm, eventA_inf_eventB]
  have hs'_ne : Q s'.1 ≠ 0 := by rwa [hs'_val]
  have h := mixed_rule_total_quasi_prob hQ Finset.univ eventA hdisj hcover
    (Finset.mem_univ (1 : Fin 2))
    (fun j _ hj1 ↦ by
      fin_cases j
      · exact hA0
      · exact False.elim (hj1 rfl))
    R_A1 hsync_A1 s' hs'_ne (eventB ib)
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.sum_singleton, hs'_val] at h
  exact h

/-- Rule of total quasi-probability when one member `k ∈ I` of the partition carries the
identically zero invariant valuation on `relativeUniverse (s k)`. -/
theorem invariant_rule_total_quasi_prob {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (s : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint s) (hcover : I.sup s = ⊤)
    {k : ι} (hk : k ∈ I) (hne : ∀ j ∈ I, j ≠ k → Q (s j) ≠ 0)
    (R_k : SyntacticSubuniverse.relativeUniverse (s k) → ℂ)
    (hinv : ∀ x : SyntacticSubuniverse.relativeUniverse (s k), R_k x = 0)
    (hQk : ∀ x : SyntacticSubuniverse.relativeUniverse (s k), Q x.1 = 0)
    (u : L) :
    Q u = (∑ j ∈ I.erase k, condQuasiProb Q (s j) u * Q (s j)) + condPreProb R_k u ∧
      Q u = ∑ j ∈ I.erase k, condQuasiProb Q (s j) u * Q (s j) := by
  classical
  let R_rel : ∀ i : ι, SyntacticSubuniverse.relativeUniverse (s i) → ℂ :=
    fun i ↦ if hik : i = k then hik ▸ R_k else relQuasiProb Q (s i)
  let a : ι → ℂ → ℂ :=
    fun i ↦ if i = k then id else fun z ↦ Q (s i) * z
  have hsync : ∀ i ∈ I, IsSynchronisedWith L Q
      (SyntacticSubuniverse.relativeUniverse (s i)) (R_rel i) (a i) := by
    intro i hi
    dsimp only [R_rel, a]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceDIte, ↓reduceIte]
      exact ⟨isAFunction_id, fun x ↦ (hinv x).trans (hQk x).symm⟩
    · split_ifs
      exact relQuasiProb_synchronised (hne i hi hik)
  have hpre := rule_total_pre_prob hQ.1 I s hdisj hcover R_rel a hsync u
  rw [hpre, ← Finset.add_sum_erase I _ hk]
  have hk_term : a k (condPreProb (R_rel k) u) = condPreProb R_k u := by
    have hRk_eq : R_rel k = R_k := by simp [R_rel]
    have hak_eq : a k = id := by simp [a]
    rw [hak_eq, hRk_eq, id_eq]
  have herase_sum : (∑ j ∈ I.erase k, a j (condPreProb (R_rel j) u)) =
      ∑ j ∈ I.erase k, condQuasiProb Q (s j) u * Q (s j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hRj_eq : R_rel j = relQuasiProb Q (s j) := by simp [R_rel, hjk]
    have haj_eq : a j = fun z ↦ Q (s j) * z := by simp [a, hjk]
    rw [haj_eq, hRj_eq, ← condQuasiProb_eq_condPreProb, mul_comm]
  have hcond_zero : condPreProb R_k u = 0 := hinv (localise (s k) u)
  rw [hk_term, herase_sum, add_comm]
  refine ⟨rfl, ?_⟩
  rw [hcond_zero, add_zero]

private lemma abUniverse_mem_eventA_one_cases (x : ABUniverse) (hxle : x ≤ eventA 1) :
    x = ⊥ ∨ x = abAtom 1 0 ∨ x = abAtom 1 1 ∨ x = eventA 1 := by
  have hnot00 : (0, 0) ∉ x := fun h ↦ by
    have hmem : (0, 0) ∈ eventA 1 := hxle h
    revert hmem
    decide
  have hnot01 : (0, 1) ∉ x := fun h ↦ by
    have hmem : (0, 1) ∈ eventA 1 := hxle h
    revert hmem
    decide
  by_cases h0 : (1, 0) ∈ x <;> by_cases h1 : (1, 1) ∈ x
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hnot00, hnot01]
  · refine Or.inr (Or.inl ?_)
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [abAtom_def, h0, h1, hnot00, hnot01]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [abAtom_def, h0, h1, hnot00, hnot01]
  · refine Or.inl ?_
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hnot00, hnot01]

/-- Invariant-subuniverse rule of total quasi-probability on `ABUniverse` when `Q ⊤ = 1` and
`Q` vanishes on `(A = 1)` and its atomic constituents `(A = 1, B = 0)`, `(A = 1, B = 1)`. -/
theorem example_rtp3_AB {Q : ABUniverse → ℂ} (hQ : IsQuasiProbability ABUniverse Q)
    (htop : Q ⊤ = 1) (hA1 : Q (eventA 1) = 0)
    (h10 : Q (abAtom 1 0) = 0) (h11 : Q (abAtom 1 1) = 0) :
    Q (eventA 0) = 1 ∧
      ∀ ib : Fin 2, Q (eventB ib) = condQuasiProb Q (eventA 0) (eventB ib) := by
  have hA0 : Q (eventA 0) = 1 := by
    have hsum : Q (eventA 0) + Q (eventA 1) = 1 := by
      rw [← hQ.1.map_sup_of_disjoint disjoint_eventA, sup_eventA, htop]
    rw [hA1, add_zero] at hsum
    exact hsum
  have hQk : ∀ x : SyntacticSubuniverse.relativeUniverse (eventA 1), Q x.1 = 0 := by
    intro x
    have hxle : x.1 ≤ eventA 1 := (SyntacticSubuniverse.mem_relativeUniverse_iff_le _ _).mp x.2
    rcases abUniverse_mem_eventA_one_cases x.1 hxle with h | h | h | h <;> rw [h]
    · exact hQ.1.map_bot
    · exact h10
    · exact h11
    · exact hA1
  refine ⟨hA0, fun ib ↦ ?_⟩
  obtain ⟨hdisj, hcover⟩ := pairwiseDisjoint_and_sup_eventA
  have h := (invariant_rule_total_quasi_prob hQ Finset.univ eventA hdisj hcover
    (Finset.mem_univ (1 : Fin 2))
    (fun j _ hj1 ↦ by
      fin_cases j
      · simp [hA0]
      · exact False.elim (hj1 rfl))
    (fun _ ↦ 0) (fun _ ↦ rfl) hQk (eventB ib)).2
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.sum_singleton, hA0, mul_one] at h
  exact h

/-- Generalised Bayes' theorem for quasi-probabilities in the stable regime (`Q t₁ ≠ 0` and
`Q t₂ ≠ 0`). -/
theorem bayes_quasi_stable {L : Type u} [BooleanAlgebra L] (Q : L → ℂ) {t₁ t₂ : L}
    (ht₁ : Q t₁ ≠ 0) (ht₂ : Q t₂ ≠ 0) :
    Q t₁ * condQuasiProb Q t₁ t₂ = Q t₂ * condQuasiProb Q t₂ t₁ ∧
      condQuasiProb Q t₁ t₂ = condQuasiProb Q t₂ t₁ * Q t₂ / Q t₁ := by
  have hb := (generalised_bayes_pre_prob Q t₁ t₂ (relQuasiProb Q t₁) (relQuasiProb Q t₂)
    (relQuasiProb_synchronised ht₁) (relQuasiProb_synchronised ht₂)).1
  have h1 : Q t₁ * condQuasiProb Q t₁ t₂ = Q t₂ * condQuasiProb Q t₂ t₁ := hb
  refine ⟨h1, ?_⟩
  rw [mul_comm (condQuasiProb Q t₂ t₁) (Q t₂), ← h1, mul_div_cancel_left₀ _ ht₁]

/-- Generalised Bayes' theorem for quasi-probabilities on `ABUniverse` in the stable regime
(`Q (eventA 0) ≠ 0` and `Q (eventB 1) ≠ 0`). -/
theorem bayes_quasi_stable_AB (Q : ABUniverse → ℂ)
    (hA0 : Q (eventA 0) ≠ 0) (hB1 : Q (eventB 1) ≠ 0) :
    condQuasiProb Q (eventA 0) (eventB 1) =
      condQuasiProb Q (eventB 1) (eventA 0) * Q (eventB 1) / Q (eventA 0) :=
  (bayes_quasi_stable Q hA0 hB1).2

/-- Generalised Bayes' theorem for quasi-probabilities in the mixed regime, expressing
`condPreProb R₁ t₂` in terms of `condQuasiProb Q t₂ t₁` and a calibrated value `R₁ s_tilde`. -/
theorem bayes_quasi_mixed {L : Type u} [BooleanAlgebra L] [Finite L]
    {Q : L → ℂ} (hQ : IsQuasiProbability L Q) {t₁ t₂ : L} (ht₂ : Q t₂ ≠ 0)
    (R₁ : SyntacticSubuniverse.relativeUniverse t₁ → ℂ) {a₁ : ℂ → ℂ}
    (hsync₁ : IsSynchronisedWith L Q (SyntacticSubuniverse.relativeUniverse t₁) R₁ a₁)
    (s_tilde : SyntacticSubuniverse.relativeUniverse t₁) (hs_tilde : Q s_tilde.1 ≠ 0) :
    condPreProb R₁ t₂ = condQuasiProb Q t₂ t₁ * Q t₂ * (R₁ s_tilde / Q s_tilde.1) := by
  have hb := (generalised_bayes_pre_prob Q t₁ t₂ R₁ (relQuasiProb Q t₂)
    hsync₁ (relQuasiProb_synchronised ht₂)).1
  have hscal := isSynchronisedWith_apply_eq_div_mul hQ t₁ R₁ hsync₁ s_tilde hs_tilde
  have ha₁_loc : a₁ (R₁ (localise t₁ t₂)) = (Q s_tilde.1 / R₁ s_tilde) * R₁ (localise t₁ t₂) :=
    hscal.2 (localise t₁ t₂)
  change a₁ (condPreProb R₁ t₂) = Q t₂ * condQuasiProb Q t₂ t₁ at hb
  change a₁ (condPreProb R₁ t₂) = (Q s_tilde.1 / R₁ s_tilde) * condPreProb R₁ t₂ at ha₁_loc
  rw [ha₁_loc] at hb
  have hRs_ne : R₁ s_tilde ≠ 0 := hscal.1
  calc
    condPreProb R₁ t₂ =
        ((Q s_tilde.1 / R₁ s_tilde) * condPreProb R₁ t₂) * (R₁ s_tilde / Q s_tilde.1) := by
      field_simp [hs_tilde, hRs_ne]
    _ = (Q t₂ * condQuasiProb Q t₂ t₁) * (R₁ s_tilde / Q s_tilde.1) := by rw [hb]
    _ = condQuasiProb Q t₂ t₁ * Q t₂ * (R₁ s_tilde / Q s_tilde.1) := by ring

/-- Mixed Generalised Bayes' theorem on `ABUniverse` for `t₁ = eventA 0`, `t₂ = eventB 1`,
calibrated at `s_tilde = localise (eventA 0) (eventB ib)` when `Q (abAtom 0 ib) ≠ 0`. -/
theorem bayes_quasi_mixed_AB {Q : ABUniverse → ℂ} (hQ : IsQuasiProbability ABUniverse Q)
    (hB1 : Q (eventB 1) ≠ 0)
    (R_A0 : SyntacticSubuniverse.relativeUniverse (eventA 0) → ℂ) {a_A : ℂ → ℂ}
    (hsync : IsSynchronisedWith ABUniverse Q
      (SyntacticSubuniverse.relativeUniverse (eventA 0)) R_A0 a_A)
    (ib : Fin 2) (h0ib : Q (abAtom 0 ib) ≠ 0) :
    condPreProb R_A0 (eventB 1) =
      condQuasiProb Q (eventB 1) (eventA 0) * Q (eventB 1) *
        (condPreProb R_A0 (eventB ib) / Q (abAtom 0 ib)) := by
  let s_tilde : SyntacticSubuniverse.relativeUniverse (eventA 0) :=
    localise (eventA 0) (eventB ib)
  have hs_val : s_tilde.1 = abAtom 0 ib := by
    dsimp only [s_tilde]
    rw [coe_localise, inf_comm, eventA_inf_eventB]
  have hs_ne : Q s_tilde.1 ≠ 0 := by rwa [hs_val]
  have h := bayes_quasi_mixed hQ hB1 R_A0 hsync s_tilde hs_ne
  rwa [hs_val] at h

/-- Joint non-vacuity witness for `bayes_quasi_mixed_AB` (`main.tex:1465–1498`): `example1QuasiProb`
satisfies `Q (eventA 0) = 0`, `Q (eventB 0) ≠ 0`, and the calibrated mixed Bayes identity with
`R_A0 := fun x ↦ example1QuasiProb x.1`, `a_A := id`, and `ib := 0`. -/
theorem example1QuasiProb_bayes_mixed_witness :
    example1QuasiProb (eventA 0) = 0 ∧
    example1QuasiProb (eventB 0) ≠ 0 ∧
    id (condPreProb
      (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ example1QuasiProb x.1)
      (eventB 0)) =
      example1QuasiProb (eventB 0) * condQuasiProb example1QuasiProb (eventB 0) (eventA 0) ∧
    condPreProb
      (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ example1QuasiProb x.1)
      (eventB 1) =
      condQuasiProb example1QuasiProb (eventB 1) (eventA 0) * example1QuasiProb (eventB 1) *
        (condPreProb
          (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ example1QuasiProb x.1)
          (eventB 0) / example1QuasiProb (abAtom 0 0)) := by
  have hB0 : example1QuasiProb (eventB 0) ≠ 0 := by
    rw [example1QuasiProb_eventB_zero]
    norm_num
  have hB1 : example1QuasiProb (eventB 1) ≠ 0 := by
    rw [example1QuasiProb_eventB_one]
    norm_num
  have h00 : example1QuasiProb (abAtom 0 0) ≠ 0 := by
    rw [example1QuasiProb_abAtom_zero_zero]
    norm_num
  have hsync : IsSynchronisedWith ABUniverse example1QuasiProb
      (SyntacticSubuniverse.relativeUniverse (eventA 0))
      (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ example1QuasiProb x.1) id :=
    ⟨isAFunction_id, fun _ ↦ rfl⟩
  refine ⟨example1QuasiProb_eventA_zero, hB0, ?_,
    bayes_quasi_mixed_AB example1QuasiProb_isQuasiProbability hB1 _ hsync 0 h00⟩
  simp only [id_eq, condPreProb_def, coe_localise, inf_comm (eventB 0), eventA_inf_eventB,
    example1QuasiProb_abAtom_zero_zero, example1QuasiProb_defined_conditionals.1,
    example1QuasiProb_eventB_zero]
  norm_num

/-- Generalised Bayes' theorem for quasi-probabilities in the invariant-subuniverse regime: if
`Q` vanishes on all of `relativeUniverse t₁` and `R₁` is a synchronised relative pre-probability on
`relativeUniverse t₁`, then `condPreProb R₁ t₂ = 0`. -/
theorem bayes_quasi_invariant {L : Type u} [BooleanAlgebra L]
    {Q : L → ℂ} {t₁ t₂ : L}
    (hQt₁ : ∀ x : SyntacticSubuniverse.relativeUniverse t₁, Q x.1 = 0)
    (R₁ : SyntacticSubuniverse.relativeUniverse t₁ → ℂ) {a₁ : ℂ → ℂ}
    (hsync₁ : IsSynchronisedWith L Q (SyntacticSubuniverse.relativeUniverse t₁) R₁ a₁) :
    condPreProb R₁ t₂ = 0 := by
  have h0 : a₁ (condPreProb R₁ t₂) = 0 :=
    (hsync₁.2 (localise t₁ t₂)).trans (hQt₁ (localise t₁ t₂))
  exact hsync₁.1.toAddEquiv.injective (h0.trans hsync₁.1.map_zero.symm)

private lemma abUniverse_mem_eventA_zero_cases (x : ABUniverse) (hxle : x ≤ eventA 0) :
    x = ⊥ ∨ x = abAtom 0 0 ∨ x = abAtom 0 1 ∨ x = eventA 0 := by
  have hnot10 : (1, 0) ∉ x := fun h ↦ by
    have hmem : (1, 0) ∈ eventA 0 := hxle h
    revert hmem
    decide
  have hnot11 : (1, 1) ∉ x := fun h ↦ by
    have hmem : (1, 1) ∈ eventA 0 := hxle h
    revert hmem
    decide
  by_cases h0 : (0, 0) ∈ x <;> by_cases h1 : (0, 1) ∈ x
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hnot10, hnot11]
  · refine Or.inr (Or.inl ?_)
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [abAtom_def, h0, h1, hnot10, hnot11]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [abAtom_def, h0, h1, hnot10, hnot11]
  · refine Or.inl ?_
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hnot10, hnot11]

/-- Invariant-subuniverse Bayes' theorem on `ABUniverse`: if `Q (abAtom 0 0) = 0` and
`Q (abAtom 0 1) = 0`, then every synchronised relative pre-probability `R_A0` on
`relativeUniverse (eventA 0)` vanishes identically, is itself a valid quasi-probability on
`relativeUniverse (eventA 0)`, and satisfies `condPreProb R_A0 (eventB 1) = 0`. -/
theorem bayes_quasi_invariant_AB {Q : ABUniverse → ℂ} (hQ : IsPreProbability ABUniverse Q)
    (h00 : Q (abAtom 0 0) = 0) (h01 : Q (abAtom 0 1) = 0)
    (R_A0 : SyntacticSubuniverse.relativeUniverse (eventA 0) → ℂ) {a_A : ℂ → ℂ}
    (hsync : IsSynchronisedWith ABUniverse Q
      (SyntacticSubuniverse.relativeUniverse (eventA 0)) R_A0 a_A) :
    (∀ x : SyntacticSubuniverse.relativeUniverse (eventA 0), R_A0 x = 0) ∧
      IsQuasiProbability (SyntacticSubuniverse.relativeUniverse (eventA 0)) R_A0 ∧
      condPreProb R_A0 (eventB 1) = 0 := by
  have hA0 : Q (eventA 0) = 0 := by
    have hdisj : Disjoint (abAtom 0 0) (abAtom 0 1) := by decide
    rw [eventA_zero_eq, hQ.map_sup_of_disjoint hdisj, h00, h01, add_zero]
  have hQt₁ : ∀ x : SyntacticSubuniverse.relativeUniverse (eventA 0), Q x.1 = 0 := by
    intro x
    have hxle : x.1 ≤ eventA 0 := (SyntacticSubuniverse.mem_relativeUniverse_iff_le _ _).mp x.2
    rcases abUniverse_mem_eventA_zero_cases x.1 hxle with h | h | h | h <;> rw [h]
    · exact hQ.map_bot
    · exact h00
    · exact h01
    · exact hA0
  have hzero : ∀ x : SyntacticSubuniverse.relativeUniverse (eventA 0), R_A0 x = 0 := by
    intro x
    have h0 : a_A (R_A0 x) = 0 := (hsync.2 x).trans (hQt₁ x)
    exact hsync.1.toAddEquiv.injective (h0.trans hsync.1.map_zero.symm)
  have hpre : IsPreProbability (SyntacticSubuniverse.relativeUniverse (eventA 0)) R_A0 :=
    IsAdditiveValuation.isPreProbability
      ⟨hzero ⊥, fun {x y} _ ↦ by rw [hzero (x ⊔ y), hzero x, hzero y, add_zero]⟩
  have hq : IsQuasiProbability (SyntacticSubuniverse.relativeUniverse (eventA 0)) R_A0 :=
    ⟨hpre, fun x ↦ ⟨0, by rw [hzero x, Rat.cast_zero]⟩, Or.inr hzero⟩
  exact ⟨hzero, hq, bayes_quasi_invariant hQt₁ R_A0 hsync⟩

end ConditionalQuasiProbabilities

/-! ### Classical probability and stability under relativisation -/

section ClassicalProbabilities

/-- A classical probability function on a Boolean algebra `L`: a rational quasi-probability with
non-negative real part everywhere (`0 ≤ (P s).re`). Since every value is rational, its imaginary
part automatically vanishes. -/
@[expose]
def IsProbabilityFunction (L : Type u) [BooleanAlgebra L] (P : L → ℂ) : Prop :=
  IsQuasiProbability L P ∧ ∀ s : L, 0 ≤ (P s).re

/-- Every classical probability function takes purely real (in fact rational) values:
`(P s).im = 0`. -/
theorem IsProbabilityFunction.im_zero {L : Type u} [BooleanAlgebra L] {P : L → ℂ}
    (hP : IsProbabilityFunction L P) (s : L) :
    (P s).im = 0 := by
  obtain ⟨q, hq⟩ := hP.1.2.1 s
  rw [hq, Complex.ratCast_im]

/-- Every value `P s` of a classical probability function equals the real cast of `(P s).re`. -/
theorem IsProbabilityFunction.eq_ofReal_re {L : Type u} [BooleanAlgebra L] {P : L → ℂ}
    (hP : IsProbabilityFunction L P) (s : L) :
    P s = ((P s).re : ℂ) :=
  Complex.ext rfl (hP.im_zero s)

/-- Every value of a classical probability function has non-negative real part. -/
theorem IsProbabilityFunction.nonneg_re {L : Type u} [BooleanAlgebra L] {P : L → ℂ}
    (hP : IsProbabilityFunction L P) (s : L) :
    0 ≤ (P s).re :=
  hP.2 s

/-- Any real-valued pre-probability of semantic dimension at most `1` whose values all share a
common sign (all non-negative or all non-positive) can be reparametrised by an `a`-function into
a classical probability function. -/
theorem exists_probabilityFunction_of_same_sign {L : Type u} [BooleanAlgebra L] [Finite L]
    {R : L → ℂ} (hR : IsPreProbability L R) (hdim : semanticDim L R ≤ 1)
    (hreal : ∀ s : L, (R s).im = 0)
    (hsign : (∀ s : L, 0 ≤ (R s).re) ∨ (∀ s : L, (R s).re ≤ 0)) :
    ∃ a : ℂ → ℂ, IsAFunction a ∧ IsProbabilityFunction L (a ∘ R) := by
  by_cases htop : R ⊤ = 0
  · have hzero : ∀ s : L, R s = 0 := by
      intro s
      have hadd : R s + R sᶜ = 0 := by
        rw [← hR.map_sup_of_disjoint disjoint_compl_right, sup_compl_eq_top, htop]
      have hre : (R s).re + (R sᶜ).re = 0 := by
        simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re hadd
      have hre0 : (R s).re = 0 := by
        rcases hsign with hpos | hneg
        · linarith [hpos s, hpos sᶜ]
        · linarith [hneg s, hneg sᶜ]
      exact Complex.ext hre0 (hreal s)
    refine ⟨id, isAFunction_id,
      ⟨⟨hR, fun s ↦ ⟨0, by rw [Function.comp_apply, id_eq, hzero s, Rat.cast_zero]⟩,
        Or.inr hzero⟩,
      fun s ↦ by rw [Function.comp_apply, id_eq, hzero s, Complex.zero_re]⟩⟩
  · obtain ⟨ha, hQ, _, _⟩ := exists_canonical_quasiProbability hR hdim htop
    refine ⟨fun z ↦ (R ⊤)⁻¹ * z, ha, hQ, fun s ↦ ?_⟩
    have hRs : R s = ((R s).re : ℂ) := Complex.ext rfl (hreal s)
    have hRt : R ⊤ = ((R ⊤).re : ℂ) := Complex.ext rfl (hreal ⊤)
    have hval : ((R ⊤)⁻¹ * R s).re = (R s).re / (R ⊤).re := by
      conv_lhs => rw [hRs, hRt]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]
    change 0 ≤ ((R ⊤)⁻¹ * R s).re
    rw [hval]
    rcases hsign with hpos | hneg
    · exact div_nonneg (hpos s) (hpos ⊤)
    · exact div_nonneg_of_nonpos (hneg s) (hneg ⊤)

/-- For a classical probability function on a well-founded (in particular finite) Boolean algebra,
`P t = 0` forces `P s = 0` for every sub-statement `s ≤ t`. -/
theorem IsProbabilityFunction.eq_zero_of_le {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {P : L → ℂ} (hP : IsProbabilityFunction L P) {s t : L} (ht : P t = 0) (hst : s ≤ t) :
    P s = 0 := by
  have hsup : s ⊔ (t \ s) = t := sup_sdiff_cancel_right hst
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hadd : P s + P (t \ s) = 0 := by
    rw [← hP.1.1.map_sup_of_disjoint hdisj, hsup, ht]
  have hre : (P s).re + (P (t \ s)).re = 0 := by
    simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re hadd
  have hre_zero : (P s).re = 0 := by
    have hs := hP.2 s
    have hts := hP.2 (t \ s)
    linarith
  exact Complex.ext hre_zero (hP.im_zero s)

/-- Monotonicity of classical probability functions: `s ≤ s' → (P s).re ≤ (P s').re`. -/
theorem IsProbabilityFunction.monotone {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {P : L → ℂ} (hP : IsProbabilityFunction L P) {s s' : L} (h : s ≤ s') :
    (P s).re ≤ (P s').re := by
  have hsup : s ⊔ (s' \ s) = s' := sup_sdiff_cancel_right h
  have hdisj : Disjoint s (s' \ s) := disjoint_sdiff_self_right
  have hadd : P s' = P s + P (s' \ s) := by
    conv_lhs => rw [← hsup]
    exact hP.1.1.map_sup_of_disjoint hdisj
  have hre : (P s').re = (P s).re + (P (s' \ s)).re := by
    simpa only [Complex.add_re] using congrArg Complex.re hadd
  have hnonneg : 0 ≤ (P (s' \ s)).re := hP.2 (s' \ s)
  linarith

/-- Appendix F (`main.tex:3198`): among rational quasi-probabilities on a well-founded
Boolean algebra, classical probability functions are characterised by monotonicity of their
real parts. -/
theorem isProbabilityFunction_iff_monotone {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {Q : L → ℂ} :
    IsProbabilityFunction L Q ↔
      IsQuasiProbability L Q ∧ ∀ ⦃s s' : L⦄, s ≤ s' → (Q s).re ≤ (Q s').re := by
  refine ⟨fun hP ↦ ⟨hP.1, fun _ _ h ↦ hP.monotone h⟩, fun ⟨hQ, hmono⟩ ↦ ⟨hQ, fun s ↦ ?_⟩⟩
  have hbot : (Q ⊥).re ≤ (Q s).re := hmono bot_le
  rwa [hQ.1.map_bot, Complex.zero_re] at hbot

/-- The relative probability `P_t` on `relativeUniverse t`, defined as `P x / P t` when `P t ≠ 0`
(equivalently `(P t).re > 0`) and `0` when `P t = 0`. -/
@[expose]
noncomputable def relProb {L : Type u} [BooleanAlgebra L] (P : L → ℂ) (t : L)
    (x : SyntacticSubuniverse.relativeUniverse t) : ℂ :=
  if P t = 0 then 0 else P x.1 / P t

lemma relProb_def {L : Type u} [BooleanAlgebra L] (P : L → ℂ) (t : L)
    (x : SyntacticSubuniverse.relativeUniverse t) :
    relProb P t x = if P t = 0 then 0 else P x.1 / P t := rfl

@[simp, grind =]
theorem relProb_apply {L : Type u} [BooleanAlgebra L] (P : L → ℂ) (t : L)
    (x : SyntacticSubuniverse.relativeUniverse t) :
    relProb P t x = if P t = 0 then 0 else P x.1 / P t := rfl

theorem relProb_of_ne_zero {L : Type u} [BooleanAlgebra L] {P : L → ℂ} {t : L} (ht : P t ≠ 0)
    (x : SyntacticSubuniverse.relativeUniverse t) :
    relProb P t x = P x.1 / P t := by
  rw [relProb_apply P t x]
  simp [ht]

theorem relProb_of_eq_zero {L : Type u} [BooleanAlgebra L] {P : L → ℂ} {t : L} (ht : P t = 0)
    (x : SyntacticSubuniverse.relativeUniverse t) :
    relProb P t x = 0 := by
  rw [relProb_apply P t x]
  simp [ht]

/-- For a probability function, `P t ≠ 0` is equivalent to `0 < (P t).re`. -/
theorem IsProbabilityFunction.ne_zero_iff_re_pos {L : Type u} [BooleanAlgebra L] {P : L → ℂ}
    (hP : IsProbabilityFunction L P) (t : L) :
    P t ≠ 0 ↔ 0 < (P t).re := by
  constructor
  · intro ht
    have hnonneg := hP.2 t
    refine lt_of_le_of_ne hnonneg fun h0 ↦ ht ?_
    exact Complex.ext h0.symm (hP.im_zero t)
  · intro hpos h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- The conditional probability `P(s | t) := P_t([s]_t)` of `s` given `t`. -/
@[expose]
noncomputable def condProb {L : Type u} [BooleanAlgebra L] (P : L → ℂ) (t s : L) : ℂ :=
  relProb P t (localise t s)

lemma condProb_def {L : Type u} [BooleanAlgebra L] (P : L → ℂ) (t s : L) :
    condProb P t s = relProb P t (localise t s) := rfl

theorem condProb_of_ne_zero {L : Type u} [BooleanAlgebra L] {P : L → ℂ} {t : L} (ht : P t ≠ 0)
    (s : L) :
    condProb P t s = P (s ⊓ t) / P t :=
  relProb_of_ne_zero ht (localise t s)

theorem condProb_of_eq_zero {L : Type u} [BooleanAlgebra L] {P : L → ℂ} {t : L} (ht : P t = 0)
    (s : L) :
    condProb P t s = 0 :=
  relProb_of_eq_zero ht (localise t s)

/-- Unconditional stability of classical probability functions under relativisation: for every
`t : L` (whether `P t ≠ 0` or `P t = 0`), `relProb P t` is a classical probability function on
`relativeUniverse t`. -/
theorem relProb_isProbabilityFunction {L : Type u} [BooleanAlgebra L] [Finite L]
    {P : L → ℂ} (hP : IsProbabilityFunction L P) (t : L) :
    IsProbabilityFunction (SyntacticSubuniverse.relativeUniverse t) (relProb P t) := by
  by_cases ht : P t = 0
  · have hzero : ∀ x : SyntacticSubuniverse.relativeUniverse t, relProb P t x = 0 :=
      relProb_of_eq_zero ht
    have hpre : IsPreProbability (SyntacticSubuniverse.relativeUniverse t) (relProb P t) := by
      refine IsAdditiveValuation.isPreProbability ⟨hzero ⊥, fun {x y} _ ↦ ?_⟩
      rw [hzero (x ⊔ y), hzero x, hzero y, add_zero]
    exact ⟨⟨hpre, fun x ↦ ⟨0, by rw [hzero x, Rat.cast_zero]⟩, Or.inr hzero⟩,
      fun x ↦ by rw [hzero x, Complex.zero_re]⟩
  · have heq : relProb P t = relQuasiProb P t := by
      ext x
      exact relProb_of_ne_zero ht x
    rw [heq]
    refine ⟨(relQuasiProb_isQuasiProbability hP.1 ht).1, fun x ↦ ?_⟩
    rw [relQuasiProb_def, hP.eq_ofReal_re x.1, hP.eq_ofReal_re t, ← Complex.ofReal_div,
      Complex.ofReal_re]
    exact div_nonneg (hP.2 x.1) (hP.2 t)

/-- When `P t ≠ 0`, `relProb P t` is synchronised with `P` via multiplication by `P t`. -/
theorem relProb_synchronised_of_ne_zero {L : Type u} [BooleanAlgebra L]
    {P : L → ℂ} {t : L} (ht : P t ≠ 0) :
    IsSynchronisedWith L P (SyntacticSubuniverse.relativeUniverse t)
      (relProb P t) (fun z ↦ P t * z) := by
  refine ⟨isAFunction_mul_left ht, fun x ↦ ?_⟩
  rw [relProb_of_ne_zero ht]
  exact mul_div_cancel₀ (P x.1) ht

/-- When `P t = 0`, `relProb P t` is already synchronised with `P` via the identity `a`-function,
because non-negativity forces `P` to vanish everywhere on `relativeUniverse t`. -/
theorem relProb_synchronised_of_eq_zero {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {P : L → ℂ} (hP : IsProbabilityFunction L P) {t : L} (ht : P t = 0) :
    IsSynchronisedWith L P (SyntacticSubuniverse.relativeUniverse t) (relProb P t) id := by
  refine ⟨isAFunction_id, fun x ↦ ?_⟩
  rw [id_eq, relProb_of_eq_zero ht]
  have hxle : x.1 ≤ t := (SyntacticSubuniverse.mem_relativeUniverse_iff_le t x.1).mp x.2
  exact (hP.eq_zero_of_le ht hxle).symm

/-- Classical rule of total probability: for any probability function `P` on a well-founded (in
particular finite) Boolean universe and any pairwise-disjoint cover `I.sup s = ⊤`,
`P u = ∑ i ∈ I, condProb P (s i) u * P (s i)` without any mixed cases. -/
theorem rule_total_prob {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {P : L → ℂ} (hP : IsProbabilityFunction L P) {ι : Type*} (I : Finset ι) (s : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint s) (hcover : I.sup s = ⊤) (u : L) :
    P u = ∑ i ∈ I, condProb P (s i) u * P (s i) := by
  classical
  let a : ι → ℂ → ℂ := fun i ↦ if P (s i) = 0 then id else fun z ↦ P (s i) * z
  have hsync : ∀ i ∈ I, IsSynchronisedWith L P
      (SyntacticSubuniverse.relativeUniverse (s i)) (relProb P (s i)) (a i) := by
    intro i _
    dsimp only [a]
    by_cases hi0 : P (s i) = 0
    · simp only [hi0, ↓reduceIte]
      exact relProb_synchronised_of_eq_zero hP hi0
    · simp only [hi0, ↓reduceIte]
      exact relProb_synchronised_of_ne_zero hi0
  have hpre := rule_total_pre_prob hP.1.1 I s hdisj hcover (fun i ↦ relProb P (s i)) a hsync u
  rw [hpre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [a]
  by_cases hi0 : P (s i) = 0
  · simp only [hi0, ↓reduceIte, id_eq, condProb_def, condPreProb_def,
      relProb_of_eq_zero hi0, zero_mul]
  · simp only [hi0, ↓reduceIte, condProb_def, condPreProb_def, mul_comm]

/-- On statements `s ≤ t` inside `relativeUniverse t`, the conditional probability `condProb P t s`
agrees with the relative probability `relProb P t`. -/
theorem condProb_eq_relProb_of_le {L : Type u} [BooleanAlgebra L] (P : L → ℂ) {t s : L}
    (h : s ≤ t) :
    condProb P t s =
      relProb P t ⟨s, (SyntacticSubuniverse.mem_relativeUniverse_iff_le t s).mpr h⟩ :=
  congrArg (relProb P t) (Subtype.ext (inf_eq_left.mpr h))

/-- Localisation equivalence relation `s₁ ~_t s₂` on `L`: `s₁` and `s₂` have the same meet with
`t` (`s₁ ⊓ t = s₂ ⊓ t`). -/
@[expose]
def condEquiv {L : Type u} [BooleanAlgebra L] (t s₁ s₂ : L) : Prop :=
  s₁ ⊓ t = s₂ ⊓ t

lemma condEquiv_def {L : Type u} [BooleanAlgebra L] (t s₁ s₂ : L) :
    condEquiv t s₁ s₂ ↔ s₁ ⊓ t = s₂ ⊓ t := Iff.rfl

/-- `condEquiv t` is an equivalence relation on `L`. -/
theorem condEquiv_equivalence {L : Type u} [BooleanAlgebra L] (t : L) :
    Equivalence (condEquiv t) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Equivalent statements under `condEquiv t` have identical conditional probabilities given `t`. -/
theorem condProb_congr_condEquiv {L : Type u} [BooleanAlgebra L] (P : L → ℂ) {t s₁ s₂ : L}
    (h : condEquiv t s₁ s₂) :
    condProb P t s₁ = condProb P t s₂ := by
  have hloc : localise t s₁ = localise t s₂ := Subtype.ext h
  exact congrArg (relProb P t) hloc

/-- Localisation equivalence classes on `ABUniverse` relative to `(A = 0)` (`eventA 0`): two
statements satisfy `condEquiv (eventA 0) s₁ s₂` precisely when they intersect
`{abAtom 0 0, abAtom 0 1}` identically, partitioning `ABUniverse` into the four fibres determined
by `localise (eventA 0)` (`⊥`, `abAtom 0 0`, `abAtom 0 1`, `eventA 0`). -/
theorem condEquiv_eventA_zero_classes (s : ABUniverse) :
    (condEquiv (eventA 0) s ⊥ ↔ (0, 0) ∉ s ∧ (0, 1) ∉ s) ∧
    (condEquiv (eventA 0) s (abAtom 0 0) ↔ (0, 0) ∈ s ∧ (0, 1) ∉ s) ∧
    (condEquiv (eventA 0) s (abAtom 0 1) ↔ (0, 0) ∉ s ∧ (0, 1) ∈ s) ∧
    (condEquiv (eventA 0) s (eventA 0) ↔ (0, 0) ∈ s ∧ (0, 1) ∈ s) := by
  have hinf : ∀ t : ABUniverse, condEquiv (eventA 0) s t ↔
      (((0, 0) ∈ s ↔ (0, 0) ∈ t) ∧ ((0, 1) ∈ s ↔ (0, 1) ∈ t)) := by
    intro t
    rw [condEquiv_def]
    constructor
    · intro heq
      have h00 := Finset.ext_iff.mp heq (0, 0)
      have h01 := Finset.ext_iff.mp heq (0, 1)
      have hm00 : (0, 0) ∈ eventA 0 := by decide
      have hm01 : (0, 1) ∈ eventA 0 := by decide
      simpa only [Finset.mem_inter, hm00, hm01, and_true] using And.intro h00 h01
    · rintro ⟨h00, h01⟩
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · have hm : (0, 0) ∈ eventA 0 := by decide
        simpa [hm] using h00
      · have hm : (0, 1) ∈ eventA 0 := by decide
        simpa [hm] using h01
      · have hm : (1, 0) ∉ eventA 0 := by decide
        simp [hm]
      · have hm : (1, 1) ∉ eventA 0 := by decide
        simp [hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hinf ⊥
  · have h00 : (0, 0) ∈ abAtom 0 0 := by decide
    have h01 : (0, 1) ∉ abAtom 0 0 := by decide
    simpa [h00, h01] using hinf (abAtom 0 0)
  · have h00 : (0, 0) ∉ abAtom 0 1 := by decide
    have h01 : (0, 1) ∈ abAtom 0 1 := by decide
    simpa [h00, h01] using hinf (abAtom 0 1)
  · have h00 : (0, 0) ∈ eventA 0 := by decide
    have h01 : (0, 1) ∈ eventA 0 := by decide
    simpa [h00, h01] using hinf (eventA 0)

/-- Uniform classical probability distribution on `ABUniverse`, assigning `1/4` to each of
the four atomic statements. -/
@[expose]
noncomputable def uniformABProb (s : ABUniverse) : ℂ :=
  (((s.card : ℚ) / 4 : ℚ) : ℂ)

lemma uniformABProb_def (s : ABUniverse) :
    uniformABProb s = (((s.card : ℚ) / 4 : ℚ) : ℂ) := rfl

/-- Unconditional non-degenerate intended-domain witness for `IsProbabilityFunction` and
`rule_total_prob` on `ABUniverse`: `uniformABProb` is a normalised classical probability
function assigning `1/4` to `abAtom 0 0` and satisfying the rule of total probability over
the partition `{eventA 0, eventA 1}`. -/
theorem uniformABProb_witness :
    IsProbabilityFunction ABUniverse uniformABProb ∧
    uniformABProb ⊤ = 1 ∧
    uniformABProb (abAtom 0 0) = 1 / 4 ∧
    ∀ s : ABUniverse, uniformABProb s =
      ∑ i : Fin 2, uniformABProb (eventA i) * condProb uniformABProb (eventA i) s := by
  have hadd : IsAdditiveValuation ABUniverse uniformABProb := by
    refine ⟨by simp [uniformABProb_def], fun {s t} hst ↦ ?_⟩
    simp only [uniformABProb_def, Finset.card_union_of_disjoint hst,
      Nat.cast_add, add_div, Rat.cast_add]
  have htop_card : (⊤ : ABUniverse).card = 4 := by decide
  have htop : uniformABProb ⊤ = 1 := by
    rw [uniformABProb_def, htop_card]
    norm_num
  have hprob : IsProbabilityFunction ABUniverse uniformABProb := by
    refine ⟨⟨hadd.isPreProbability, fun s ↦ ⟨(s.card : ℚ) / 4, rfl⟩, Or.inl htop⟩, fun s ↦ ?_⟩
    rw [uniformABProb_def, Complex.ratCast_re]
    exact Rat.cast_nonneg.mpr (by positivity)
  have hatom_card : (abAtom 0 0).card = 1 := by decide
  have hatom : uniformABProb (abAtom 0 0) = 1 / 4 := by
    rw [uniformABProb_def, hatom_card]
    norm_num
  obtain ⟨hdisj, hcover⟩ := pairwiseDisjoint_and_sup_eventA
  refine ⟨hprob, htop, hatom, fun s ↦ ?_⟩
  rw [rule_total_prob hprob Finset.univ eventA hdisj hcover s]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end ClassicalProbabilities

end Papers.arxiv_2602_12334
