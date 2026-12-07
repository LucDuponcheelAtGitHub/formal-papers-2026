module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guorui Ma, Zhifei Yan, "Sharp threshold for
   Hamilton cycles in randomly perturbed sparse graphs", arXiv:2605.29553 (v2),
   https://arxiv.org/abs/2605.29553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Random Expansion in Binomial Random Graphs

Formalizes the uniform expansion properties `(E1)`--`(E3)` (`HasExpansionPropE1`,
`HasExpansionPropE2`, `HasExpansionPropE3`) and asymptotic high-probability expansion
(`claim_e1`, `claim_e2`, `claim_e3`, `lem_expansion`, `lem_expansion_intended_witness`)
for `G(V, p)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29553.HasExpansionPropE1`,
  `Papers.arxiv_2605_29553.hasExpansionPropE1_def`,
  `Papers.arxiv_2605_29553.hasExpansionPropE1_iff_externalNeighborFinset`.
* `Papers.arxiv_2605_29553.HasExpansionPropE2`,
  `Papers.arxiv_2605_29553.hasExpansionPropE2_def`,
  `Papers.arxiv_2605_29553.hasExpansionPropE2_iff_externalNeighborFinset`.
* `Papers.arxiv_2605_29553.HasExpansionPropE3`,
  `Papers.arxiv_2605_29553.hasExpansionPropE3_def`.
* `Papers.arxiv_2605_29553.claim_e1`, `Papers.arxiv_2605_29553.claim_e2`,
  `Papers.arxiv_2605_29553.claim_e3`, `Papers.arxiv_2605_29553.lem_expansion`,
  `Papers.arxiv_2605_29553.lem_expansion_intended_witness`.

## Source correspondence

Corresponds to Section 3 of `HCbbl2.tex`:
properties `\label{E1}`--`\label{E3}`, claims `\label{claim:e1}`--`\label{claim:e3}`, and
`Lemma \label{lem:expansion}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29553

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Expansion Properties (E1), (E2), and (E3) -/

section ExpansionProperties

/-- Expansion property `(E1)` for `R` with parameters `K`, `d`, `lam`: every vertex subset `X`
with `K * d / lam ≤ |X| ≤ K * |V| / (2 * lam)` has `> lam * |X| / K` external neighbors. -/
def HasExpansionPropE1 {V : Type*} [Fintype V] (R : SimpleGraph V) (K d lam : ℝ) : Prop :=
  ∀ X : Finset V, K * d / lam ≤ (X.card : ℝ) →
    (X.card : ℝ) ≤ K * (Fintype.card V : ℝ) / (2 * lam) →
    lam * (X.card : ℝ) / K < ((R.externalNeighborSet (X : Set V)).ncard : ℝ)

/-- Definitional unfolding of `HasExpansionPropE1`. -/
theorem hasExpansionPropE1_def {V : Type*} [Fintype V] (R : SimpleGraph V) (K d lam : ℝ) :
    HasExpansionPropE1 R K d lam =
      (∀ X : Finset V, K * d / lam ≤ (X.card : ℝ) →
        (X.card : ℝ) ≤ K * (Fintype.card V : ℝ) / (2 * lam) →
        lam * (X.card : ℝ) / K < ((R.externalNeighborSet (X : Set V)).ncard : ℝ)) := rfl

/-- Characterization of `HasExpansionPropE1` using `R.externalNeighborFinset`. -/
theorem hasExpansionPropE1_iff_externalNeighborFinset {V : Type*} [Fintype V]
    (R : SimpleGraph V) (K d lam : ℝ) :
    HasExpansionPropE1 R K d lam ↔
      ∀ X : Finset V, K * d / lam ≤ (X.card : ℝ) →
        (X.card : ℝ) ≤ K * (Fintype.card V : ℝ) / (2 * lam) →
        lam * (X.card : ℝ) / K < ((R.externalNeighborFinset X).card : ℝ) := by
  simp [HasExpansionPropE1]

/-- Expansion property `(E2)` for `R` with parameters `K`, `lam`: every vertex subset `X`
with `K * |V| / (2 * lam) < |X| ≤ |V| / 4` has `> |V| / 2` external neighbors. -/
def HasExpansionPropE2 {V : Type*} [Fintype V] (R : SimpleGraph V) (K lam : ℝ) : Prop :=
  ∀ X : Finset V, K * (Fintype.card V : ℝ) / (2 * lam) < (X.card : ℝ) →
    (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 4 →
    (Fintype.card V : ℝ) / 2 < ((R.externalNeighborSet (X : Set V)).ncard : ℝ)

/-- Definitional unfolding of `HasExpansionPropE2`. -/
theorem hasExpansionPropE2_def {V : Type*} [Fintype V] (R : SimpleGraph V) (K lam : ℝ) :
    HasExpansionPropE2 R K lam =
      (∀ X : Finset V, K * (Fintype.card V : ℝ) / (2 * lam) < (X.card : ℝ) →
        (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 4 →
        (Fintype.card V : ℝ) / 2 < ((R.externalNeighborSet (X : Set V)).ncard : ℝ)) := rfl

/-- Characterization of `HasExpansionPropE2` using `R.externalNeighborFinset`. -/
theorem hasExpansionPropE2_iff_externalNeighborFinset {V : Type*} [Fintype V]
    (R : SimpleGraph V) (K lam : ℝ) :
    HasExpansionPropE2 R K lam ↔
      ∀ X : Finset V, K * (Fintype.card V : ℝ) / (2 * lam) < (X.card : ℝ) →
        (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 4 →
        (Fintype.card V : ℝ) / 2 < ((R.externalNeighborFinset X).card : ℝ) := by
  simp [HasExpansionPropE2]

/-- Expansion property `(E3)` for `R`: any two disjoint vertex subsets `A` and `B` of size
`≥ |V| / 4` have at least one `R`-edge between them. -/
def HasExpansionPropE3 {V : Type*} [Fintype V] (R : SimpleGraph V) : Prop :=
  ∀ A B : Finset V, Disjoint A B → (Fintype.card V : ℝ) / 4 ≤ (A.card : ℝ) →
    (Fintype.card V : ℝ) / 4 ≤ (B.card : ℝ) → ∃ a ∈ A, ∃ b ∈ B, R.Adj a b

/-- Definitional unfolding of `HasExpansionPropE3`. -/
theorem hasExpansionPropE3_def {V : Type*} [Fintype V] (R : SimpleGraph V) :
    HasExpansionPropE3 R =
      (∀ A B : Finset V, Disjoint A B → (Fintype.card V : ℝ) / 4 ≤ (A.card : ℝ) →
        (Fintype.card V : ℝ) / 4 ≤ (B.card : ℝ) → ∃ a ∈ A, ∃ b ∈ B, R.Adj a b) := rfl

end ExpansionProperties

/-! ### 2. Elementary Arithmetic, Asymptotic, and Binomial Helpers -/

section Helpers

private lemma choose_le_exp_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  by_cases hkn : k ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hterm : ((k : ℝ) / n) ^ k * (n.choose k : ℝ) ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * 1 ^ (n - j) := by
      simpa [mul_comm, mul_assoc] using Finset.single_le_sum
        (f := fun j ↦ (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * 1 ^ (n - j))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    have hbin : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * 1 ^ (n - j) =
        ((k : ℝ) / n + 1) ^ n := by rw [add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp_le : ((k : ℝ) / n + 1) ^ n ≤ (Real.exp 1) ^ k := by
      have h1 : ((k : ℝ) / n + 1) ^ n ≤ (Real.exp ((k : ℝ) / n)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((k : ℝ) / n)]) n
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne'] at h1
      rw [← Real.exp_nat_mul, mul_one]; exact h1
    calc
      (n.choose k : ℝ) = ((n : ℝ) / k) ^ k * (((k : ℝ) / n) ^ k * (n.choose k : ℝ)) := by
        rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hk_pos.ne', div_self hn_pos.ne', one_pow,
          one_mul]
      _ ≤ ((n : ℝ) / k) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left (hterm.trans (hbin ▸ hexp_le)) (by positivity)
      _ = (Real.exp 1 * n / k) ^ k := by rw [← mul_pow]; ring_nf
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn), Nat.cast_zero]; positivity

private lemma choose_mono_left_of_le_half {n x m : ℕ} (hxm : x ≤ m) (hm : 2 * m ≤ n) :
    n.choose x ≤ n.choose m := by
  induction m, hxm using Nat.le_induction with
  | base => exact le_rfl
  | @succ k _ ih =>
    have hmul : (k + 1) * n.choose k ≤ (k + 1) * n.choose (k + 1) :=
      (Nat.mul_le_mul_right _ (by omega : k + 1 ≤ n - k)).trans_eq
        (by rw [Nat.mul_comm, ← Nat.choose_succ_right_eq n k, Nat.mul_comm])
    exact (ih (by omega)).trans (Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k))

private lemma one_sub_pow_le_one_sub_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : ℕ) :
    (1 - u) ^ x ≤ 1 - u * x + u ^ 2 * (x : ℝ) ^ 2 / 2 := by
  induction x with
  | zero => simp
  | @succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu1); rw [← pow_succ'] at hmul
    have hrem : 0 ≤ u ^ 2 / 2 + u ^ 3 * (k : ℝ) ^ 2 / 2 := by positivity
    push_cast; linarith

private lemma one_sub_pow_le_exp_neg {u : ℝ} (hu : u ≤ 1) (m : ℕ) :
    (1 - u) ^ m ≤ Real.exp (-u * m) :=
  (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) m).trans_eq
    (by rw [← Real.exp_nat_mul, mul_comm])

private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.sq_sqrt hy.le, Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)]

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  refine squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_nonneg (Real.log_nonneg hx) (by linarith))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx_pos : 0 < x := by linarith
        calc
          Real.log x / x ≤ (2 * Real.sqrt x) / x :=
            div_le_div_of_nonneg_right (log_le_two_sqrt hx_pos) hx_pos.le
          _ = 2 / Real.sqrt x := by
            conv_lhs => rhs; rw [← Real.mul_self_sqrt hx_pos.le]
            rw [mul_div_mul_right _ _ (Real.sqrt_pos.mpr hx_pos).ne'])
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2,
      fun x hx ↦ (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le
        (Real.sqrt_le_sqrt hx))⟩))

private lemma tendsto_nat_mul_exp_neg_zero {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hlog : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (1 / 2 : ℝ) * r n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-r n)) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (by filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hln hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        calc
          (n : ℝ) * Real.exp (-r n) = Real.exp (Real.log n - r n) := by
            conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_add, ← sub_eq_add_neg]
          _ ≤ Real.exp (-(1 / 2 : ℝ) * r n) := Real.exp_le_exp.mpr (by linarith))
    (Real.tendsto_exp_atBot.comp (by
      rw [show (fun n : ℕ ↦ -(1 / 2 : ℝ) * r n) = fun n ↦ -((1 / 2 : ℝ) * r n) by ext n; ring]
      exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by norm_num) hr)))

private lemma tendsto_nat_mul_exp_neg_const_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * n)) atTop (nhds 0) := by
  simpa [neg_mul] using tendsto_nat_mul_exp_neg_zero
    (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop) (by
      filter_upwards [(tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_le_nhds (by positivity : 0 < c / 2)), eventually_ge_atTop (1 : ℕ)] with n hn hn1
      linarith [(div_le_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mp hn])

private lemma four_pow_mul_exp_le_nat_mul {n : ℕ} (hn1 : 1 ≤ n) (a : ℝ) :
    (4 : ℝ) ^ n * Real.exp (-a * n) ≤ (n : ℝ) * Real.exp (-(a - 2 * Real.log 2) * n) := by
  have h4 : (4 : ℝ) ^ n = Real.exp (2 * Real.log 2 * n) := by
    rw [show (4 : ℝ) = Real.exp (2 * Real.log 2) by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
          Real.exp_log (by norm_num)]; norm_num,
      ← Real.exp_nat_mul]; ring_nf
  rw [h4, ← Real.exp_add, show 2 * Real.log 2 * n + -a * n = -(a - 2 * Real.log 2) * n by ring]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast hn1)

private lemma tendsto_one_sub_of_compl_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Finite (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (E : ∀ n, Set (Ω n))
    (hE : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) := by
  simp_rw [fun n ↦ show (μ n).real (E n) = 1 - (μ n).real (E n)ᶜ by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE

private lemma tendsto_inter_three_of_tendsto_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Finite (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (A₁ A₂ A₃ : ∀ n, Set (Ω n))
    (h₁ : Tendsto (fun n ↦ (μ n).real (A₁ n)) atTop (nhds 1))
    (h₂ : Tendsto (fun n ↦ (μ n).real (A₂ n)) atTop (nhds 1))
    (h₃ : Tendsto (fun n ↦ (μ n).real (A₃ n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (μ n).real (A₁ n ∩ (A₂ n ∩ A₃ n))) atTop (nhds 1) := by
  have hc : ∀ (A : ∀ n, Set (Ω n)), Tendsto (fun n ↦ (μ n).real (A n)) atTop (nhds 1) →
      Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (nhds 0) := fun A hA ↦ by
    simp_rw [fun n ↦ probReal_compl_eq_one_sub (Set.toFinite (A n)).measurableSet]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hA
  refine tendsto_one_sub_of_compl_tendsto_zero μ _
    (squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (hc A₁ h₁).add ((hc A₂ h₂).add (hc A₃ h₃))))
  rw [show (A₁ n ∩ (A₂ n ∩ A₃ n))ᶜ = (A₁ n)ᶜ ∪ ((A₂ n)ᶜ ∪ (A₃ n)ᶜ) by
    ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto]
  exact (measureReal_union_le (A₁ n)ᶜ ((A₂ n)ᶜ ∪ (A₃ n)ᶜ)).trans
    (add_le_add le_rfl (measureReal_union_le (A₂ n)ᶜ (A₃ n)ᶜ))

private lemma binomialRandom_notMem_edgeSet_finset {V : Type*} [Finite V]
    (p : unitInterval) (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    G(V, p) {R : SimpleGraph V | ∀ e ∈ E, e ∉ R.edgeSet} =
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ #E := by
  classical
  let H : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
  have hedge : H.edgeSet = (E : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, (Set.disjoint_left.mpr fun e he ↦ hdiag e he).sdiff_eq_left]
  rw [show {R : SimpleGraph V | ∀ e ∈ E, e ∉ R.edgeSet} = {R : SimpleGraph V | Disjoint H R} by
      ext R; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← disjoint_edgeSet, hedge, Set.disjoint_left]
      simp only [Finset.mem_coe],
    binomialRandom_disjoint p (hedge ▸ E.finite_toSet), hedge, Set.ncard_coe_finset]

private lemma binomialRandom_biInter_notMem_externalNeighborSet {V : Type*} [Finite V]
    (X : Finset V) (p : unitInterval) (F : Finset {w : V // w ∉ X}) :
    G(V, p) (⋂ w ∈ F, {G : SimpleGraph V | w.1 ∉ G.externalNeighborSet (X : Set V)}) =
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ (X.card * #F) := by
  classical
  let star : {w : V // w ∉ X} → Finset (Sym2 V) := fun w ↦ X.image fun u ↦ s(u, w.1)
  have hstar_card : ∀ w : {w : V // w ∉ X}, #(star w) = X.card := fun w ↦
    Finset.card_image_of_injOn fun u₁ hu₁ u₂ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rfl; exact False.elim (w.2 hu₁)]
  let E : Finset (Sym2 V) := F.biUnion star
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ w.2 (h ▸ hu)
  have hcardE : #E = X.card * #F := by
    rw [Finset.card_biUnion fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨u₂, _, h⟩ := Finset.mem_image.mp he₂
      rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨rfl, hw⟩ <;>
        [exact hne (Subtype.ext hw.symm); exact w₂.2 (hw ▸ hu₁)]]
    simp_rw [hstar_card, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [show (⋂ w ∈ F, {G : SimpleGraph V | w.1 ∉ G.externalNeighborSet (X : Set V)}) =
      {R : SimpleGraph V | ∀ e ∈ E, e ∉ R.edgeSet} by
      ext G
      simp only [Set.mem_iInter₂, Set.mem_ofPred_eq, mem_externalNeighborSet_iff,
        not_exists, not_and]
      refine ⟨fun hG e he hadj ↦ ?_, fun hG w hwF _ u huX hadj ↦ ?_⟩
      · obtain ⟨w, hwF, hw⟩ := Finset.mem_biUnion.mp he
        obtain ⟨u, huX, rfl⟩ := Finset.mem_image.mp hw; exact hG w hwF w.2 u huX hadj
      · exact hG s(u, w.1) (Finset.mem_biUnion.mpr ⟨w, hwF, Finset.mem_image.mpr ⟨u, huX, rfl⟩⟩)
          hadj,
    binomialRandom_notMem_edgeSet_finset p E hdiag, hcardE]

private lemma hasLaw_indicator_bernoulli_of_probReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Set Ω} (hmB : MeasurableSet B)
    {q : unitInterval} (hreal : P.real B = (q : ℝ)) :
    HasLaw (B.indicator fun _ : Ω ↦ (1 : ℕ)) Ber((1 : ℕ), 0, q) P := by
  have hm : Measurable (B.indicator fun _ : Ω ↦ (1 : ℕ)) := measurable_const.indicator hmB
  refine ⟨hm.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply hm (measurableSet_singleton k)]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show B.indicator (fun _ : Ω ↦ (1 : ℕ)) ⁻¹' {0} = Bᶜ by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω], probReal_compl_eq_one_sub hmB, hreal]
    exact (bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0)
      (by simp) rfl).symm
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [show B.indicator (fun _ : Ω ↦ (1 : ℕ)) ⁻¹' {1} = B by
        ext ω; by_cases hω : ω ∈ B <;> simp [hω], hreal]
      exact (bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1)
        rfl (by simp)).symm
    · rw [show B.indicator (fun _ : Ω ↦ (1 : ℕ)) ⁻¹' {k} = ∅ by
        ext ω; by_cases hω : ω ∈ B <;> simp [hω, Ne.symm hk0, Ne.symm hk1], measureReal_empty]
      exact (bernoulliMeasure_real_apply_of_notMem_of_notMem q (measurableSet_singleton k)
        (by simpa using Ne.symm hk1) (by simpa using Ne.symm hk0)).symm

private lemma hasLaw_ncard_externalNeighborSet_binomialRandom {V : Type*} [Fintype V]
    (X : Finset V) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ (G.externalNeighborSet (X : Set V)).ncard)
      Bin(Fintype.card V - X.card,
        ⟨1 - (1 - (p : ℝ)) ^ X.card,
          sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)),
          sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) X.card)⟩)
      G(V, p) := by
  classical
  let q : unitInterval := ⟨1 - (1 - (p : ℝ)) ^ X.card,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) X.card)⟩
  let W := {w : V // w ∉ X}
  let A : W → Set (SimpleGraph V) :=
    fun w ↦ {G : SimpleGraph V | w.1 ∉ G.externalNeighborSet X}
  have hsingle : ∀ w : W, G(V, p) (A w) = (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ X.card :=
    fun w ↦ by simpa [A] using binomialRandom_biInter_notMem_externalNeighborSet X p {w}
  have hindA : iIndepSet A G(V, p) :=
    (iIndepSet_iff_meas_biInter fun w ↦ (Set.toFinite _).measurableSet).mpr fun F ↦ by
      rw [binomialRandom_biInter_notMem_externalNeighborSet X p F]
      simp_rw [hsingle, Finset.prod_const, pow_mul]
  let Y : W → SimpleGraph V → ℕ := fun w ↦
    ({G : SimpleGraph V | w.1 ∈ G.externalNeighborSet X}).indicator (fun _ ↦ (1 : ℕ))
  have hindY : iIndepFun Y G(V, p) :=
    (hindA.iIndepFun_indicator.comp (fun _ k ↦ 1 - k) (fun _ ↦ Measurable.of_discrete)).congr
      fun w ↦ Eventually.of_forall fun G ↦ by
        change (1 - (A w).indicator (fun _ ↦ (1 : ℕ)) G) =
          ({G' : SimpleGraph V | w.1 ∈ G'.externalNeighborSet (X : Set V)}).indicator
            (fun _ ↦ (1 : ℕ)) G
        by_cases hG : G ∈ {G' : SimpleGraph V | w.1 ∈ G'.externalNeighborSet (X : Set V)}
        · rw [Set.indicator_of_mem hG,
            Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq]; exact not_not.mpr hG)]; rfl
        · rw [Set.indicator_of_notMem hG,
            Set.indicator_of_mem (by rw [Set.mem_ofPred_eq]; exact hG)]; rfl
  have hlawY : ∀ w : W, HasLaw (Y w) Ber((1 : ℕ), 0, q) G(V, p) := fun w ↦
    hasLaw_indicator_bernoulli_of_probReal (Set.toFinite _).measurableSet (by
      rw [show {G : SimpleGraph V | w.1 ∈ G.externalNeighborSet X} = (A w)ᶜ by ext G; simp [A],
        probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, measureReal_def, hsingle w]
      simp [q])
  have hsum_law := (hasLaw_sum_pi_bernoulliMeasure W q).comp
    ⟨AEMeasurable.of_eval fun w ↦ (hlawY w).aemeasurable, by
      rw [hindY.map_fun_eq_pi_map fun w ↦ (hlawY w).aemeasurable]
      congr 1; ext w : 1; exact (hlawY w).map_eq⟩
  rw [Fintype.card_congr (⟨fun w ↦ ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w.1, w.2⟩⟩,
      fun w ↦ ⟨w.1, (Finset.mem_sdiff.mp w.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      W ≃ ↥(Finset.univ \ X)),
    Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ X),
    Finset.card_univ] at hsum_law
  have hfun : ((fun ω : W → ℕ ↦ ∑ w : W, ω w) ∘ fun G w ↦ Y w G) =
      fun G : SimpleGraph V ↦ (G.externalNeighborSet (X : Set V)).ncard := by
    ext G; rw [ncard_externalNeighborSet_coe, Function.comp_apply]
    have hsum_eq : (∑ w : W, Y w G) =
        #(Finset.univ.filter fun w : W ↦ w.1 ∈ G.externalNeighborFinset X) := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      change ({G' : SimpleGraph V | w.1 ∈ G'.externalNeighborSet (X : Set V)}).indicator
        (fun _ ↦ (1 : ℕ)) G = _
      by_cases hw : G ∈ {G' : SimpleGraph V | w.1 ∈ G'.externalNeighborSet (X : Set V)}
      · rw [Set.indicator_of_mem hw]
        simp only [(G.mem_externalNeighborFinset_iff).mpr ((G.mem_externalNeighborSet_iff).mp hw),
          ↓reduceIte]
      · rw [Set.indicator_of_notMem hw]
        simp only [show w.1 ∉ G.externalNeighborFinset X from fun h ↦
          hw ((G.mem_externalNeighborSet_iff).mpr ((G.mem_externalNeighborFinset_iff).mp h)),
          ↓reduceIte]
    rw [hsum_eq]
    exact Finset.card_bij (fun (w : W) _ ↦ w.1) (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, (G.mem_externalNeighborFinset_iff.mp hy).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  rwa [hfun] at hsum_law

private lemma binomialRandom_real_exists_finset_le {V : Type*} [Fintype V]
    {n : ℕ} (hn : Fintype.card V = n) (p : unitInterval) (P : Finset V → Prop)
    (hP_card : ∀ X : Finset V, P X → X.card ∈ Finset.Icc 1 n)
    (badX : Finset V → Set (SimpleGraph V)) {bound : ℝ} (hbound_nn : 0 ≤ bound)
    (hbound : ∀ x ∈ Finset.Icc 1 n, (∃ X : Finset V, P X ∧ X.card = x) →
      ∃ t : ℝ, (∀ X : Finset V, P X → X.card = x → (G(V, p)).real (badX X) ≤ t) ∧
        (n.choose x : ℝ) * t ≤ bound) :
    (G(V, p)).real {R : SimpleGraph V | ∃ X : Finset V, P X ∧ R ∈ badX X} ≤
      (n : ℝ) * bound := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun x ↦ ∃ X : Finset V, P X ∧ X.card = x
  have hsub : {R : SimpleGraph V | ∃ X : Finset V, P X ∧ R ∈ badX X} ⊆
      ⋃ x ∈ S, ⋃ X ∈ ((Finset.univ : Finset V).powersetCard x).filter P, badX X :=
    fun _ ⟨X, hPX, hR⟩ ↦ Set.mem_biUnion (Finset.mem_filter.mpr ⟨hP_card X hPX, X, hPX, rfl⟩)
      (Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩, hPX⟩) hR)
  calc
    (G(V, p)).real {R : SimpleGraph V | ∃ X : Finset V, P X ∧ R ∈ badX X}
      ≤ ∑ x ∈ S, ∑ X ∈ ((Finset.univ : Finset V).powersetCard x).filter P,
          (G(V, p)).real (badX X) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ _ ∈ S, bound := Finset.sum_le_sum fun x hx ↦ by
        obtain ⟨hx_icc, X₀, hPX₀, hX₀⟩ := Finset.mem_filter.mp hx
        obtain ⟨t, ht_le, ht_bound⟩ := hbound x hx_icc ⟨X₀, hPX₀, hX₀⟩
        refine (Finset.sum_le_sum fun X hX ↦ ht_le X (Finset.mem_filter.mp hX).2
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [hn]))
          (measureReal_nonneg.trans (ht_le X₀ hPX₀ hX₀))).trans ht_bound
    _ ≤ (n : ℝ) * bound := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) hbound_nn

private lemma binomialRandom_real_bipartite_empty_union_le
    {V : Type*} [Fintype V] (p : unitInterval)
    (P : Finset (Finset V × Finset V)) (hdisj : ∀ xy ∈ P, Disjoint xy.1 xy.2)
    {c : ℝ} (hbound : ∀ xy ∈ P, c ≤ (xy.1.card : ℝ) * (xy.2.card : ℝ) * (p : ℝ)) :
    (G(V, p)).real
        {R : SimpleGraph V | ∃ xy ∈ P, ∀ a ∈ xy.1, ∀ b ∈ xy.2, ¬ R.Adj a b} ≤
      (4 : ℝ) ^ Fintype.card V * Real.exp (-c) := by
  classical
  let ev : Finset V × Finset V → Set (SimpleGraph V) := fun xy ↦
    {R : SimpleGraph V | ∀ a ∈ xy.1, ∀ b ∈ xy.2, ¬ R.Adj a b}
  calc
    (G(V, p)).real {R : SimpleGraph V | ∃ xy ∈ P, ∀ a ∈ xy.1, ∀ b ∈ xy.2, ¬ R.Adj a b}
      ≤ ∑ xy ∈ P, (G(V, p)).real (ev xy) := by
        rw [show {R : SimpleGraph V | ∃ xy ∈ P, ∀ a ∈ xy.1, ∀ b ∈ xy.2, ¬ R.Adj a b} =
          ⋃ xy ∈ P, ev xy by ext R; simp [ev]]
        exact measureReal_biUnion_finset_le P ev
    _ ≤ ∑ _ ∈ P, Real.exp (-c) := Finset.sum_le_sum fun xy hxy ↦ by
        have hdisj_xy : Disjoint xy.1 xy.2 := hdisj xy hxy
        let E : Finset (Sym2 V) := (xy.1 ×ˢ xy.2).image fun q ↦ s(q.1, q.2)
        have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
          rw [Sym2.mk_isDiag_iff]; intro heq; exact Finset.disjoint_left.mp hdisj_xy ha (heq ▸ hb)
        have hcardE : #E = xy.1.card * xy.2.card := by
          rw [Finset.card_image_of_injOn, Finset.card_product]
          rintro ⟨a₁, b₁⟩ hq₁ ⟨a₂, b₂⟩ hq₂ hq
          rcases Finset.mem_product.mp hq₁ with ⟨ha₁, hb₁⟩
          rcases Finset.mem_product.mp hq₂ with ⟨ha₂, hb₂⟩
          dsimp only at ha₁ hb₁ ha₂ hb₂; simp only [Prod.mk.injEq]
          rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact ⟨rfl, rfl⟩; exact False.elim (Finset.disjoint_left.mp hdisj_xy ha₁ hb₂)]
        rw [show ev xy = {R : SimpleGraph V | ∀ e ∈ E, e ∉ R.edgeSet} by
            ext R; simp only [ev, Set.mem_ofPred_eq, E, Finset.mem_image, Finset.mem_product]
            exact ⟨fun hR e ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ hadj ↦ by subst h; exact hR a ha b hb hadj,
              fun hR a ha b hb hadj ↦ hR s(a, b) ⟨(a, b), ⟨ha, hb⟩, rfl⟩ hadj⟩,
          measureReal_def, binomialRandom_notMem_edgeSet_finset p E hdiag, hcardE,
          ENNReal.toReal_pow]
        refine (one_sub_pow_le_exp_neg p.2.2 (xy.1.card * xy.2.card)).trans (Real.exp_le_exp.mpr ?_)
        rw [show ((xy.1.card * xy.2.card : ℕ) : ℝ) = (xy.1.card : ℝ) * (xy.2.card : ℝ) by
          push_cast; ring]
        linarith [hbound xy hxy]
    _ ≤ (4 : ℝ) ^ Fintype.card V * Real.exp (-c) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast (Finset.card_le_card (fun xy _ ↦ Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
             Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)).trans_eq (by
            rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, ← mul_pow]; norm_num))
          (Real.exp_pos (-c)).le

private lemma prob_bipartite_empty_nat_mul_le {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn1 : 1 ≤ n) (p : unitInterval)
    (P : Finset (Finset V × Finset V)) (hdisj : ∀ xy ∈ P, Disjoint xy.1 xy.2)
    {a : ℝ} (hbound : ∀ xy ∈ P, a * n ≤ (xy.1.card : ℝ) * (xy.2.card : ℝ) * (p : ℝ)) :
    (G(V, p)).real
        {R : SimpleGraph V | ∃ xy ∈ P, ∀ x ∈ xy.1, ∀ y ∈ xy.2, ¬ R.Adj x y} ≤
      (n : ℝ) * Real.exp (-(a - 2 * Real.log 2) * n) := by
  have h := binomialRandom_real_bipartite_empty_union_le p P hdisj hbound
  rw [hcard, ← neg_mul] at h; exact h.trans (four_pow_mul_exp_le_nat_mul hn1 a)

private lemma expansion_asymp_eventually {η : ℝ} (hη : 0 < η) {α : ℕ → ℝ}
    (hα_zero : Tendsto α atTop (nhds 0))
    (hd_log : Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) :
    (∀ᶠ n in atTop, 2 ≤ Nat.ceil (α n * n)) ∧ (∀ᶠ n in atTop, 0 < α n) ∧
    Tendsto (fun n ↦ (1 + η) * Real.log (1 / α n)) atTop atTop ∧
    (∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) := by
  have hd_ge2 : ∀ᶠ n in atTop, 2 ≤ Nat.ceil (α n * n) := by
    filter_upwards [hd_log.eventually (eventually_ge_atTop (4 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with n h4 hn
    have hl : (1 / 2 : ℝ) ≤ Real.log n := by
      linarith [Real.log_two_gt_d9,
        Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2 : ℝ) ≤ n)]
    exact_mod_cast ((by norm_num : (2 : ℝ) = 4 * (1 / 2 : ℝ)).trans_le
      ((mul_le_mul h4 hl (by norm_num) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by linarith))))
  have hα_pos : ∀ᶠ n in atTop, 0 < α n := by
    filter_upwards [hd_ge2, eventually_ge_atTop (1 : ℕ)] with n hd hn1
    have h1_lt : (1 : ℝ) < α n * n := by
      by_contra! hle
      have hceil : Nat.ceil (α n * n) ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  have hinv_atTop : Tendsto (fun n ↦ 1 / α n) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [hα_pos, hα_zero.eventually (eventually_lt_nhds (inv_pos.mpr hM_pos))] with
      n hpos hlt
    simpa [one_div] using (le_max_left M 1).trans ((lt_inv_comm₀ hpos hM_pos).mp hlt).le
  exact ⟨hd_ge2, hα_pos, Tendsto.const_mul_atTop (by linarith)
    (Real.tendsto_log_atTop.comp hinv_atTop), hp⟩

private lemma tendsto_add_log_div_self_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ (c + Real.log x) / x) atTop (nhds 0) := by
  rw [show (fun x : ℝ ↦ (c + Real.log x) / x) = fun x ↦ c / x + Real.log x / x by ext x; ring]
  simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).add tendsto_log_div_self_atTop

private lemma exp_choose_le_of_mul_le {n x : ℕ} (hn0 : 0 < n) (hx1 : 1 ≤ x) {lam α γ : ℝ}
    (hlam_pos : 0 < lam) (hα_pos : 0 < α) (hnx : (n : ℝ) / x ≤ lam / α)
    (hlog : (1 + Real.log lam + Real.log (1 / α)) / lam ≤ 1 - γ) :
    (n.choose x : ℝ) ≤ Real.exp ((1 - γ) * (lam * x)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hbase_pos : 0 < Real.exp 1 * n / x := by positivity
  have hbase_le : Real.exp 1 * n / x ≤ Real.exp 1 * lam * (1 / α) :=
    ((by ring : Real.exp 1 * n / x = Real.exp 1 * ((n : ℝ) / x)).trans_le
      (mul_le_mul_of_nonneg_left hnx (Real.exp_pos 1).le)).trans_eq (by ring)
  have hlog_le : Real.log (Real.exp 1 * n / x) ≤ 1 + Real.log lam + Real.log (1 / α) := by
    have h1 := Real.log_le_log hbase_pos hbase_le
    rwa [Real.log_mul (mul_ne_zero (Real.exp_pos 1).ne' hlam_pos.ne')
      (one_div_ne_zero hα_pos.ne'),
      Real.log_mul (Real.exp_pos 1).ne' hlam_pos.ne', Real.log_exp] at h1
  refine (choose_le_exp_mul_div_pow n x hx1).trans ?_
  calc
    (Real.exp 1 * n / x) ^ x = (Real.exp (Real.log (Real.exp 1 * n / x))) ^ x := by
      rw [Real.exp_log hbase_pos]
    _ = Real.exp ((lam * x) * (Real.log (Real.exp 1 * n / x) / lam)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hlam_pos.ne']
    _ ≤ Real.exp ((1 - γ) * (lam * x)) := Real.exp_le_exp.mpr (by
      rw [mul_comm (1 - γ)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hlog_le hlam_pos.le).trans hlog) (by positivity))

end Helpers

/-! ### 3. Main Expansion Claims, Uniform Expansion Lemma, and Witness -/

section MainTheorems

private lemma prob_externalNeighborSet_le_linear {V : Type*} [Fintype V]
    {n x : ℕ} (hn : Fintype.card V = n) (X : Finset V) (hXcard : X.card = x)
    (p : unitInterval) {δ : ℝ} (hδ0 : 0 ≤ δ) {lam K : ℝ}
    (hthresh : lam * (x : ℝ) / K ≤
      (1 - δ) * ((1 - (1 - (p : ℝ)) ^ x) * ((n - x : ℕ) : ℝ))) :
    (G(V, p)).real {R : SimpleGraph V |
        ((R.externalNeighborSet (X : Set V)).ncard : ℝ) ≤ lam * (X.card : ℝ) / K} ≤
      Real.exp (-((1 - (1 - (p : ℝ)) ^ x) * ((n - x : ℕ) : ℝ)) * δ ^ 2 / 2) := by
  have hlaw := hasLaw_ncard_externalNeighborSet_binomialRandom X p; rw [hn, hXcard] at hlaw
  exact (measureReal_mono (fun R hR ↦ by
      simp only [Set.mem_ofPred_eq, hXcard] at hR ⊢; exact hR.trans hthresh)
    (measure_ne_top _ _)).trans (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw hδ0)

private lemma prob_externalNeighborSet_le_small {V : Type*} [Fintype V]
    {n x : ℕ} (hn : Fintype.card V = n) (hx_pos : 0 < (x : ℝ)) (hxn : x ≤ n)
    {K a₀ lam : ℝ} (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1 / 4) (hK_ge8 : 8 ≤ K)
    (hlam_ge1 : K / (2 * a₀) ≤ lam) (hlam_pos : 0 < lam)
    (hhi : (x : ℝ) ≤ K * n / (2 * lam)) (ha : lam * (x : ℝ) / n ≤ a₀)
    {p : unitInterval} (hp_eq : (p : ℝ) = lam / n)
    {rate : ℝ} (hrate : rate =
      (1 - a₀) ^ 2 * (1 - (1 + Real.log (K * (1 - a₀) ^ 2)) / (K * (1 - a₀) ^ 2)))
    (X : Finset V) (hXcard : X.card = x) :
    (G(V, p)).real {R : SimpleGraph V |
        ((R.externalNeighborSet (X : Set V)).ncard : ℝ) ≤ lam * (X.card : ℝ) / K} ≤
      Real.exp (-rate * (lam * x)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < x := by exact_mod_cast hx_pos
    exact_mod_cast (by omega : 0 < n)
  have hnx_ge : (1 - a₀) * n ≤ ((n - x : ℕ) : ℝ) := by
    have hx_le_a0n : (x : ℝ) ≤ a₀ * n := hhi.trans ((div_le_iff₀ (by positivity)).mpr (by
      have h1 : K * n ≤ lam * (2 * a₀ * n) :=
        (by field_simp [ha₀_pos.ne'] : K * n = (K / (2 * a₀)) * (2 * a₀ * n)).trans_le
          (mul_le_mul_of_nonneg_right hlam_ge1 (by positivity))
      linarith))
    rw [Nat.cast_sub hxn]; linarith
  have hqx_ge : (lam * x / n) * (1 - a₀) ≤ 1 - (1 - (p : ℝ)) ^ x := by
    have hpow := one_sub_pow_le_one_sub_add_sq p.2.1 p.2.2 x; rw [hp_eq] at hpow ⊢
    have hpow' : (1 - lam / n) ^ x ≤
        1 - (lam * x / n) + (lam * x / n) * ((lam * x / n) / 2) := by convert hpow using 1; ring
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - a₀ ≤ 1 - (lam * x / n) / 2)
      (by positivity : 0 ≤ lam * x / n)
    linarith
  have hlaw := hasLaw_ncard_externalNeighborSet_binomialRandom X p; rw [hn, hXcard] at hlaw
  set qx : unitInterval := ⟨1 - (1 - (p : ℝ)) ^ x,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) x)⟩
  have hμ_ge : (1 - a₀) ^ 2 * (lam * x) ≤ (qx : ℝ) * ((n - x : ℕ) : ℝ) :=
    (by field_simp [hn_pos.ne'] :
      (1 - a₀) ^ 2 * (lam * x) = ((lam * x / n) * (1 - a₀)) * ((1 - a₀) * n)).trans_le
      (mul_le_mul hqx_ge hnx_ge (mul_nonneg (by linarith) hn_pos.le) qx.2.1)
  have hM_ge : (2 : ℝ) ≤ K * (1 - a₀) ^ 2 := by nlinarith
  let δ : ℝ := 1 - 1 / (K * (1 - a₀) ^ 2)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hδ1 : δ < 1 := by
    dsimp [δ]; linarith [show (0 : ℝ) < 1 / (K * (1 - a₀) ^ 2) by positivity]
  have hthresh : lam * (x : ℝ) / K ≤ (1 - δ) * ((qx : ℝ) * ((n - x : ℕ) : ℝ)) := by
    rw [show 1 - δ = 1 / (K * (1 - a₀) ^ 2) by dsimp [δ]; ring]
    exact (by field_simp [show (1 - a₀ : ℝ) ≠ 0 by linarith] :
      lam * (x : ℝ) / K = (1 / (K * (1 - a₀) ^ 2)) * ((1 - a₀) ^ 2 * (lam * x))).trans_le
      (mul_le_mul_of_nonneg_left hμ_ge (by positivity))
  have hrate_id : bennettRate (-δ) =
      1 - (1 + Real.log (K * (1 - a₀) ^ 2)) / (K * (1 - a₀) ^ 2) := by
    rw [bennettRate_def, show 1 + -δ = (K * (1 - a₀) ^ 2)⁻¹ by dsimp [δ]; ring, Real.log_inv]
    dsimp [δ]; field_simp; ring
  have hben_nn : 0 ≤ 1 - (1 + Real.log (K * (1 - a₀) ^ 2)) / (K * (1 - a₀) ^ 2) :=
    hrate_id ▸ bennettRate_nonneg_of_gt_neg_one (by linarith)
  refine (measureReal_mono (fun R hR ↦ by
      simp only [Set.mem_ofPred_eq, hXcard] at hR ⊢; exact hR.trans hthresh)
    (measure_ne_top _ _)).trans
    ((measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial hlaw hδ0 hδ1).trans
      (Real.exp_le_exp.mpr (by rw [hrate_id, hrate]; nlinarith)))

private lemma prob_externalNeighborSet_le_large {V : Type*} [Fintype V]
    {n x : ℕ} (hn : Fintype.card V = n) (hn_pos : 0 < (n : ℝ)) (hxn : x ≤ n)
    {K a₀ lam : ℝ} (ha₀_pos : 0 < a₀) (hK_ge : 8 / (1 - Real.exp (-a₀)) ≤ K)
    (hlam_ge2 : 8 * K ≤ lam) (hlam_pos : 0 < lam)
    (hhi : (x : ℝ) ≤ K * n / (2 * lam)) (ha : a₀ < lam * (x : ℝ) / n)
    {p : unitInterval} (hp_eq : (p : ℝ) = lam / n)
    {c₂ : ℝ} (hc₂ : c₂ = (45 / 2048 : ℝ) * (1 - Real.exp (-a₀)))
    (X : Finset V) (hXcard : X.card = x) :
    (G(V, p)).real {R : SimpleGraph V |
        ((R.externalNeighborSet (X : Set V)).ncard : ℝ) ≤ lam * (X.card : ℝ) / K} ≤
      Real.exp (-c₂ * n) := by
  have h1ea₀_pos : 0 < 1 - Real.exp (-a₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_ge
  have h1_x2lam : (x : ℝ) * (2 * lam) ≤ K * n := (le_div_iff₀ (by positivity)).mp hhi
  have hnx_ge : (15 / 16 : ℝ) * n ≤ ((n - x : ℕ) : ℝ) := by
    rw [Nat.cast_sub hxn]; linarith [show (16 : ℝ) * (x : ℝ) ≤ (n : ℝ) by nlinarith]
  set a : ℝ := lam * (x : ℝ) / n
  have ha_le : a ≤ K / 2 := by dsimp [a]; rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hqx_ge : 1 - Real.exp (-a) ≤ 1 - (1 - (p : ℝ)) ^ x := by
    have hpow := one_sub_pow_le_exp_neg p.2.2 x
    rw [show -(p : ℝ) * (x : ℝ) = -a by rw [hp_eq]; dsimp [a]; ring] at hpow; linarith
  by_cases ha2 : a ≤ 2
  · have hμ_ge : (15 / 16 : ℝ) * (1 - Real.exp (-a₀)) * n ≤
        (1 - (1 - (p : ℝ)) ^ x) * ((n - x : ℕ) : ℝ) :=
      (by ring : (15 / 16 : ℝ) * (1 - Real.exp (-a₀)) * n =
        (1 - Real.exp (-a₀)) * ((15 / 16 : ℝ) * n)).trans_le
        (mul_le_mul (by linarith [Real.exp_le_exp.mpr (by linarith : -a ≤ -a₀)]) hnx_ge
          (by positivity)
          (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))))
    have hthresh : lam * (x : ℝ) / K ≤
        (1 - 1 / 2) * ((1 - (1 - (p : ℝ)) ^ x) * ((n - x : ℕ) : ℝ)) := by
      have h2K : (2 : ℝ) / K ≤ (1 / 4 : ℝ) * (1 - Real.exp (-a₀)) := by
        rw [div_le_iff₀ hK_pos]; linarith [(div_le_iff₀ h1ea₀_pos).mp hK_ge]
      have h1 : lam * (x : ℝ) / K ≤ (1 / 4 : ℝ) * (1 - Real.exp (-a₀)) * n :=
        ((by dsimp [a]; field_simp [hn_pos.ne', hK_pos.ne'] :
          lam * (x : ℝ) / K = a * (n / K)).trans_le
          ((mul_le_mul_of_nonneg_right ha2 (by positivity)).trans_eq (by ring))).trans
          (mul_le_mul_of_nonneg_right h2K hn_pos.le)
      nlinarith
    refine (prob_externalNeighborSet_le_linear hn X hXcard p (by norm_num) hthresh).trans
      (Real.exp_le_exp.mpr (by rw [hc₂]; nlinarith))
  · push Not at ha2
    have h2lt : (4 : ℝ) < Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; linarith
    have hexp_inv : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; norm_num; exact h2lt
    have hexp2 : Real.exp (-a) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (by linarith : -a ≤ -2)).trans hexp_inv.le
    have hμ_ge : (45 / 64 : ℝ) * n ≤ (1 - (1 - (p : ℝ)) ^ x) * ((n - x : ℕ) : ℝ) :=
      (by ring : (45 / 64 : ℝ) * n = (3 / 4 : ℝ) * ((15 / 16 : ℝ) * n)).trans_le
        (mul_le_mul (by linarith) hnx_ge (by positivity)
          (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))))
    have hthresh : lam * (x : ℝ) / K ≤
        (1 - 1 / 4) * ((1 - (1 - (p : ℝ)) ^ x) * ((n - x : ℕ) : ℝ)) := by
      have h1 : lam * (x : ℝ) / K ≤ n / 2 :=
        ((by dsimp [a]; field_simp [hn_pos.ne', hK_pos.ne'] :
          lam * (x : ℝ) / K = a * (n / K)).trans_le
          (mul_le_mul_of_nonneg_right ha_le (by positivity))).trans_eq
          (by field_simp [hK_pos.ne'])
      nlinarith
    refine (prob_externalNeighborSet_le_linear hn X hXcard p (by norm_num) hthresh).trans
      (Real.exp_le_exp.mpr ?_)
    have hc₂_le : c₂ ≤ 45 / 2048 := by rw [hc₂]; nlinarith [Real.exp_pos (-a₀)]
    nlinarith

private lemma claim_e1_union_bound {V : Type*} [Fintype V]
    {n : ℕ} (hn : Fintype.card V = n) {η K a₀ rate c₂ : ℝ} (hη : 0 < η)
    (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1 / 4) (hK_ge : 8 / (1 - Real.exp (-a₀)) ≤ K)
    (hK_ge8 : 8 ≤ K) {α d lam : ℝ} (hα_pos : 0 < α) (hd_pos : 0 < d) (hd_ge : α * n ≤ d)
    (hlam_ge : max (K / (2 * a₀)) (8 * K) ≤ lam)
    {p : unitInterval} (hp_eq : (p : ℝ) = lam / n)
    (hlog_bound : (1 + Real.log lam + Real.log (1 / α)) / lam ≤ 1 - η / (2 * (1 + η)))
    (hrate : rate = (1 - a₀) ^ 2 * (1 - (1 + Real.log (K * (1 - a₀) ^ 2)) / (K * (1 - a₀) ^ 2)))
    (hc1 : 1 - η / (4 * (1 + η)) ≤ rate)
    (hc₂ : c₂ = (45 / 2048 : ℝ) * (1 - Real.exp (-a₀)))
    (hchoose_bound : ∀ m : ℕ, m = Nat.floor (K * n / (2 * lam)) → 1 ≤ m →
      (n.choose m : ℝ) ≤ Real.exp (c₂ / 2 * n)) :
    (G(V, p)).real {R : SimpleGraph V | ¬ HasExpansionPropE1 R K d lam} ≤
      (n : ℝ) * (Real.exp (-(η / (4 * (1 + η))) * K * d) + Real.exp (-(c₂ / 2) * n)) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hlam_ge)
  refine (measureReal_mono (fun R hR ↦ by
      simp only [Set.mem_ofPred_eq, hasExpansionPropE1_def, hn, not_forall, not_lt] at hR
      obtain ⟨X, hlo, hhi, hbad⟩ := hR; exact ⟨X, ⟨hlo, hhi⟩, hbad⟩)
    (measure_ne_top _ _)).trans (binomialRandom_real_exists_finset_le hn p
      (fun X ↦ K * d / lam ≤ (X.card : ℝ) ∧ (X.card : ℝ) ≤ K * n / (2 * lam))
      (fun X ⟨hlo, _⟩ ↦ by
        have hpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hlo
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hpos, hn ▸ Finset.card_le_univ X⟩)
      (fun X ↦ {R : SimpleGraph V |
        ((R.externalNeighborSet (X : Set V)).ncard : ℝ) ≤ lam * (X.card : ℝ) / K})
      (by positivity) ?_)
  rintro x hx_icc ⟨X₀, ⟨hlo, hhi⟩, hX₀⟩; rw [hX₀] at hlo hhi
  obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx_icc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  by_cases ha : lam * (x : ℝ) / n ≤ a₀
  · refine ⟨Real.exp (-rate * (lam * x)), fun X _ hXcard ↦ prob_externalNeighborSet_le_small hn
      hx_pos hxn ha₀_pos ha₀_le hK_ge8 ((le_max_left _ _).trans hlam_ge) hlam_pos hhi ha hp_eq hrate
      X hXcard, ?_⟩
    have hchoose_le : (n.choose x : ℝ) ≤ Real.exp ((1 - η / (2 * (1 + η))) * (lam * x)) :=
      exp_choose_le_of_mul_le (by omega) hx1 hlam_pos hα_pos (by
        rw [div_le_div_iff₀ hx_pos hα_pos]
        have h1 : K * (α * n) ≤ x * lam := (div_le_iff₀ hlam_pos).mp
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_ge (by positivity))
            hlam_pos.le).trans hlo)
        nlinarith [mul_pos hα_pos hn_pos, (by linarith : (1 : ℝ) ≤ K)]) hlog_bound
    have hgap : (1 - η / (2 * (1 + η))) - rate ≤ -(η / (4 * (1 + η))) := by
      have hη_eq : η / (2 * (1 + η)) = 2 * (η / (4 * (1 + η))) := by field_simp; ring
      rw [hη_eq]; linarith
    have hKd : K * d ≤ lam * x := by rw [mul_comm lam]; exact (div_le_iff₀ hlam_pos).mp hlo
    have hη_pos : 0 < η / (4 * (1 + η)) := by positivity
    have hle1 : (n.choose x : ℝ) * Real.exp (-rate * (lam * x)) ≤
        Real.exp (-(η / (4 * (1 + η))) * K * d) :=
      calc
        (n.choose x : ℝ) * Real.exp (-rate * (lam * x))
          ≤ Real.exp ((1 - η / (2 * (1 + η))) * (lam * x)) * Real.exp (-rate * (lam * x)) :=
            mul_le_mul_of_nonneg_right hchoose_le (Real.exp_pos _).le
        _ = Real.exp (((1 - η / (2 * (1 + η))) - rate) * (lam * x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(η / (4 * (1 + η))) * K * d) :=
            Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hgap (by positivity)).trans
              (by nlinarith))
    exact hle1.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · push Not at ha
    refine ⟨Real.exp (-c₂ * n), fun X _ hXcard ↦ prob_externalNeighborSet_le_large hn hn_pos hxn
      ha₀_pos hK_ge ((le_max_right _ _).trans hlam_ge) hlam_pos hhi ha hp_eq hc₂ X hXcard, ?_⟩
    let m : ℕ := Nat.floor (K * n / (2 * lam)); have hxm : x ≤ m := Nat.le_floor hhi
    have hm2 : 2 * m ≤ n := by
      have hlam_ge2 : 8 * K ≤ lam := (le_max_right _ _).trans hlam_ge
      have hdiv : K * (n : ℝ) / (2 * lam) ≤ (n : ℝ) / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hn_pos.le]
      exact_mod_cast (by linarith [Nat.floor_le (by positivity : 0 ≤ K * n / (2 * lam))] :
        (2 : ℝ) * (m : ℝ) ≤ (n : ℝ))
    have hle2 : (n.choose x : ℝ) * Real.exp (-c₂ * n) ≤ Real.exp (-(c₂ / 2) * n) :=
      calc
        (n.choose x : ℝ) * Real.exp (-c₂ * n)
          ≤ (n.choose m : ℝ) * Real.exp (-c₂ * n) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choose_mono_left_of_le_half hxm hm2))
              (Real.exp_pos _).le
        _ ≤ Real.exp ((c₂ / 2) * n) * Real.exp (-c₂ * n) :=
            mul_le_mul_of_nonneg_right (hchoose_bound m rfl (le_trans hx1 hxm))
              (Real.exp_pos _).le
        _ = Real.exp (-(c₂ / 2) * n) := by rw [← Real.exp_add]; ring_nf
    exact hle2.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Property `(E1)` holds asymptotically almost surely in `G(V n, p n)` for all sufficiently
large constants `K = K(η)` (uniformly in `V`, `α`, and `p`). -/
theorem claim_e1.{u}
    (η : ℝ) (hη : 0 < η) :
    ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀,
      ∀ {V : ℕ → Type u} [∀ n, Fintype (V n)],
        (∀ n, Fintype.card (V n) = n) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop (nhds 0) →
          Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop →
          ∀ (p : ℕ → unitInterval),
            (∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) →
            Tendsto (fun n ↦ (G(V n, p n)).real
              {R : SimpleGraph (V n) |
                HasExpansionPropE1 R K (Nat.ceil (α n * n)) ((1 + η) * Real.log (1 / α n))})
              atTop (nhds 1) := by
  let γ : ℝ := η / (2 * (1 + η)); have hγ_pos : 0 < γ := by positivity
  let a₀ : ℝ := min (1 / 4) (γ / 8); have ha₀_pos : 0 < a₀ := lt_min (by norm_num) (by positivity)
  have ha₀_le : a₀ ≤ 1 / 4 := min_le_left _ _
  refine ⟨max (max 8 (8 / (1 - Real.exp (-a₀)))) ((12 / γ) ^ 2 / (1 - a₀) ^ 2),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun K hK {V} _ hcard α hα_zero hd_log p hp ↦ ?_⟩
  obtain ⟨hd_ge2, hα_pos, hlam_atTop, hp_eq⟩ := expansion_asymp_eventually hη hα_zero hd_log hp
  have hK_ge8 : 8 ≤ K := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hK
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK_ge8
  set rate : ℝ := (1 - a₀) ^ 2 * (1 - (1 + Real.log (K * (1 - a₀) ^ 2)) / (K * (1 - a₀) ^ 2))
  have hc1 : 1 - η / (4 * (1 + η)) ≤ rate := by
    set M : ℝ := K * (1 - a₀) ^ 2
    have h1a₀_pos : 0 < 1 - a₀ := by linarith
    have hM_sq : (12 / γ) ^ 2 ≤ M :=
      (div_le_iff₀ (pow_pos h1a₀_pos 2)).mp ((le_max_right _ _).trans hK)
    have hM_pos : 0 < M := mul_pos hK_pos (pow_pos h1a₀_pos 2)
    have hsqrt_M : 12 / γ ≤ Real.sqrt M :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hM_sq)
    have hγ_lt1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (by positivity)]; linarith
    have hM_ge4 : (4 : ℝ) ≤ M := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le
      ((pow_le_pow_left₀ (by norm_num) ((le_div_iff₀ hγ_pos).mpr (by linarith)) 2).trans hM_sq)
    have hlogM : (1 + Real.log M) / M ≤ γ / 4 := by
      have h1 : Real.log M ≤ 2 * Real.sqrt M := log_le_two_sqrt hM_pos
      have h2 : (1 : ℝ) ≤ Real.sqrt M :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      calc
        (1 + Real.log M) / M ≤ (3 * Real.sqrt M) / M :=
          div_le_div_of_nonneg_right (by linarith) hM_pos.le
        _ = 3 / Real.sqrt M := by
          conv_lhs => rhs; rw [(Real.mul_self_sqrt hM_pos.le).symm]
          rw [mul_div_mul_right _ _ (Real.sqrt_pos.mpr hM_pos).ne']
        _ ≤ 3 / (12 / γ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_M
        _ = γ / 4 := by field_simp; ring
    have h1a₀_sq : 1 - γ / 4 ≤ (1 - a₀) ^ 2 := by
      nlinarith [sq_nonneg a₀, min_le_right (1 / 4) (γ / 8)]
    have hquad : 1 - η / (4 * (1 + η)) ≤ (1 - γ / 4) * (1 - γ / 4) := by
      rw [show η / (4 * (1 + η)) = γ / 2 by dsimp [γ]; field_simp; ring]; nlinarith [sq_nonneg γ]
    exact hquad.trans (mul_le_mul h1a₀_sq (by linarith) (by linarith) (by linarith))
  let d : ℕ → ℕ := fun n ↦ Nat.ceil (α n * n); let L : ℕ → ℝ := fun n ↦ Real.log (1 / α n)
  let lam : ℕ → ℝ := fun n ↦ (1 + η) * L n; set c₂ : ℝ := (45 / 2048 : ℝ) * (1 - Real.exp (-a₀))
  have hc₂_pos : 0 < c₂ :=
    mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hlog_ev : ∀ᶠ n in atTop, (1 + Real.log (lam n) + L n) / lam n ≤ 1 - γ := by
    filter_upwards [((tendsto_add_log_div_self_atTop 1).comp hlam_atTop).eventually
        (eventually_le_nhds (by positivity : 0 < γ)),
      hlam_atTop.eventually (eventually_gt_atTop 0)] with n hn hlam_pos
    have hn' : (1 + Real.log (lam n)) / lam n ≤ γ := hn
    have hL_pos : 0 < L n := by have : 0 < (1 + η) * L n := hlam_pos; nlinarith
    have hL_eq : L n / lam n = 1 / (1 + η) := by
      change L n / ((1 + η) * L n) = 1 / (1 + η)
      rw [mul_comm (1 + η), div_mul_cancel_left₀ hL_pos.ne', one_div]
    rw [show (1 + Real.log (lam n) + L n) / lam n = (1 + Real.log (lam n)) / lam n + L n / lam n by
      ring, hL_eq]
    have hγ_id : γ + 1 / (1 + η) = 1 - γ := by
      dsimp [γ]; field_simp [show (1 + η : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hchoose_ev : ∀ᶠ n in atTop, ∀ m : ℕ, m = Nat.floor (K * n / (2 * lam n)) → 1 ≤ m →
      (n.choose m : ℝ) ≤ Real.exp (c₂ / 2 * n) := by
    have hu_atTop : Tendsto (fun n ↦ 2 * lam n / K) atTop atTop :=
      (Tendsto.const_mul_atTop (by norm_num) hlam_atTop).atTop_div_const hK_pos
    have hlog_u : Tendsto (fun u : ℝ ↦ Real.log (2 * Real.exp 1 * u) / u) atTop (nhds 0) :=
      (tendsto_add_log_div_self_atTop (Real.log (2 * Real.exp 1))).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [Real.log_mul (by positivity) hu.ne'])
    filter_upwards [(hlog_u.comp hu_atTop).eventually
        (eventually_le_nhds (by positivity : 0 < c₂ / 2)),
      hu_atTop.eventually (eventually_ge_atTop (16 : ℝ)),
      hlam_atTop.eventually (eventually_gt_atTop 0)] with n hln hu16 hlam_pos m hm_eq hm1
    subst hm_eq; set u : ℝ := 2 * lam n / K
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hm_le : (Nat.floor (K * n / (2 * lam n)) : ℝ) ≤ K * n / (2 * lam n) :=
      Nat.floor_le (by positivity)
    have hm_ge_half : K * n / (4 * lam n) ≤ (Nat.floor (K * n / (2 * lam n)) : ℝ) := by
      have h1 : K * n / (2 * lam n) ≤ 2 * (Nat.floor (K * n / (2 * lam n)) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (K * n / (2 * lam n))
        have hm1' : (1 : ℝ) ≤ (Nat.floor (K * n / (2 * lam n)) : ℝ) := by exact_mod_cast hm1
        linarith
      have hhalf : K * n / (4 * ((1 + η) * Real.log (1 / α n))) =
          (1 / 2 : ℝ) * (K * n / (2 * ((1 + η) * Real.log (1 / α n)))) := by field_simp; ring
      change K * n / (4 * ((1 + η) * Real.log (1 / α n))) ≤
        (Nat.floor (K * n / (2 * lam n)) : ℝ)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra! hn0
      have hn0' : (n : ℝ) = 0 := le_antisymm hn0 hn_nonneg
      rw [hn0', mul_zero, zero_div, Nat.floor_zero] at hm1; omega
    have hbase_le : Real.exp 1 * n / Nat.floor (K * n / (2 * lam n)) ≤ 2 * Real.exp 1 * u :=
      (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ Real.exp 1 * n)
        (by positivity : 0 < K * n / (4 * lam n)) hm_ge_half).trans_eq
        (by dsimp [u]; field_simp [hK_pos.ne', hn_pos.ne', hlam_pos.ne']; ring)
    have h2eu_pos : 0 < 2 * Real.exp 1 * u := by positivity
    have hlog_pos : 0 < Real.log (2 * Real.exp 1 * u) :=
      Real.log_pos (by nlinarith [Real.exp_one_gt_two])
    refine (choose_le_exp_mul_div_pow n _ hm1).trans ?_
    calc
      (Real.exp 1 * n / Nat.floor (K * n / (2 * lam n))) ^ Nat.floor (K * n / (2 * lam n))
        ≤ (2 * Real.exp 1 * u) ^ Nat.floor (K * n / (2 * lam n)) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
      _ = Real.exp ((Nat.floor (K * n / (2 * lam n)) : ℝ) * Real.log (2 * Real.exp 1 * u)) := by
          conv_lhs => rw [← Real.exp_log h2eu_pos, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((K * n / (2 * lam n)) * Real.log (2 * Real.exp 1 * u)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_le hlog_pos.le)
      _ = Real.exp ((Real.log (2 * Real.exp 1 * u) / u) * n) := by
          congr 1; dsimp [u]; field_simp [hK_pos.ne', hlam_pos.ne']
      _ ≤ Real.exp (c₂ / 2 * n) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hln hn_nonneg)
  have hterm1_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(η / (4 * (1 + η))) * K * d n))
      atTop (nhds 0) := by
    let c₁ : ℝ := (η / (4 * (1 + η))) * K; have hc₁_pos : 0 < c₁ := by positivity
    have hd_atTop : Tendsto (fun n : ℕ ↦ (d n : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro b
      filter_upwards [hd_log.eventually (eventually_ge_atTop (max b 0)),
        eventually_ge_atTop (3 : ℕ)] with n hn3 h3
      have hlog1 : (1 : ℝ) ≤ Real.log n := by
        linarith [Real.log_three_gt_d9,
          Real.log_le_log (by norm_num) (by exact_mod_cast h3 : (3 : ℝ) ≤ n)]
      exact (le_max_left b 0).trans (hn3.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        zero_lt_one hlog1).trans_eq (div_one _)))
    have hlog₁ : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (1 / 2 : ℝ) * (c₁ * (d n : ℝ)) := by
      filter_upwards [hd_log.eventually (eventually_ge_atTop (2 / c₁)),
        eventually_ge_atTop (2 : ℕ)] with n hdn hn2
      have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n))
      have h2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog_pos).mp hdn) hc₁_pos.le
      rw [show c₁ * ((2 / c₁) * Real.log n) = 2 * Real.log n by field_simp [hc₁_pos.ne']] at h2
      linarith
    simpa [c₁, neg_mul, mul_assoc] using
      tendsto_nat_mul_exp_neg_zero (Tendsto.const_mul_atTop hc₁_pos hd_atTop) hlog₁
  have hsum_zero : Tendsto (fun (n : ℕ) ↦
      (n : ℝ) * (Real.exp (-(η / (4 * (1 + η))) * K * d n) + Real.exp (-(c₂ / 2) * n)))
      atTop (nhds 0) := by
    rw [show (fun (n : ℕ) ↦
        (n : ℝ) * (Real.exp (-(η / (4 * (1 + η))) * K * d n) + Real.exp (-(c₂ / 2) * n))) =
        fun (n : ℕ) ↦ (n : ℝ) * Real.exp (-(η / (4 * (1 + η))) * K * d n) +
          (n : ℝ) * Real.exp (-(c₂ / 2) * n) by ext n; ring]
    simpa using hterm1_zero.add (tendsto_nat_mul_exp_neg_const_mul (half_pos hc₂_pos))
  change Tendsto (fun n ↦ (G(V n, p n)).real
    {R : SimpleGraph (V n) | HasExpansionPropE1 R K (d n) (lam n)}) atTop (nhds 1)
  refine tendsto_one_sub_of_compl_tendsto_zero (fun n ↦ G(V n, p n)) _
    (squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero)
  filter_upwards [hd_ge2, hα_pos,
    hlam_atTop.eventually (eventually_ge_atTop (max (K / (2 * a₀)) (8 * K))), hp_eq, hlog_ev,
    hchoose_ev] with n hd2 hpos hlam_ge hpn hlog hch
  exact claim_e1_union_bound (V := V n) (hcard n) hη ha₀_pos ha₀_le
    ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hK) hK_ge8 hpos
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hd2) (Nat.le_ceil _) hlam_ge hpn hlog
    rfl hc1 rfl hch

/-- Property `(E2)` holds asymptotically almost surely in `G(V n, p n)` for all sufficiently
large constants `K = K(η)` (uniformly in `V`, `α`, and `p`). -/
theorem claim_e2.{u}
    (η : ℝ) (hη : 0 < η) :
    ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀,
      ∀ {V : ℕ → Type u} [∀ n, Fintype (V n)],
        (∀ n, Fintype.card (V n) = n) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop (nhds 0) →
          Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop →
          ∀ (p : ℕ → unitInterval),
            (∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) →
            Tendsto (fun n ↦ (G(V n, p n)).real
              {R : SimpleGraph (V n) |
                HasExpansionPropE2 R K ((1 + η) * Real.log (1 / α n))})
              atTop (nhds 1) := by
  classical
  refine ⟨20, by norm_num, fun K hK {V} _ hcard α hα_zero hd_log p hp ↦ ?_⟩
  obtain ⟨_, _, hlam_atTop, hp_eq⟩ := expansion_asymp_eventually hη hα_zero hd_log hp
  let lam : ℕ → ℝ := fun n ↦ (1 + η) * Real.log (1 / α n)
  have hc_pos : 0 < K / 10 - 2 * Real.log 2 := by
    have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  refine tendsto_one_sub_of_compl_tendsto_zero (fun n ↦ G(V n, p n)) _
    (squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_nat_mul_exp_neg_const_mul hc_pos))
  filter_upwards [hlam_atTop.eventually (eventually_gt_atTop 0), hp_eq,
    eventually_ge_atTop (12 : ℕ)] with n hlam_pos hpn hn12
  let P : Finset (Finset (V n) × Finset (V n)) :=
    ((Finset.univ : Finset (V n)).powerset ×ˢ (Finset.univ : Finset (V n)).powerset).filter
      fun xy ↦ Disjoint xy.1 xy.2 ∧ K * n / (2 * lam n) < (xy.1.card : ℝ) ∧ xy.2.card = n / 4
  have hsub : ({R : SimpleGraph (V n) | HasExpansionPropE2 R K (lam n)})ᶜ ⊆
      {R : SimpleGraph (V n) | ∃ xy ∈ P, ∀ a ∈ xy.1, ∀ b ∈ xy.2, ¬ R.Adj a b} := by
    intro R hR
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hasExpansionPropE2_def, hcard n,
      not_forall, not_lt] at hR
    obtain ⟨X, hlo, _, hbad⟩ := hR
    let U : Finset (V n) := (Finset.univ \ X) \ R.externalNeighborFinset X
    have hU_card : n / 4 ≤ U.card := by
      have hU_eq : U.card = n - X.card - (R.externalNeighborFinset X).card := by
        rw [Finset.card_sdiff_of_subset
            (R.externalNeighborFinset_subset_sdiff fun _ _ _ _ ↦ Finset.mem_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard n]
      have hX_nat : X.card ≤ n / 4 := by
        have h2 : 4 * X.card ≤ n := by exact_mod_cast (by linarith : (4 : ℝ) * X.card ≤ n)
        omega
      have hN_nat : (R.externalNeighborFinset X).card ≤ n / 2 := by
        rw [← R.ncard_externalNeighborSet_coe X]
        have h2 : 2 * (R.externalNeighborSet (X : Set (V n))).ncard ≤ n := by
          exact_mod_cast (by linarith :
            (2 : ℝ) * (R.externalNeighborSet (X : Set (V n))).ncard ≤ n)
        omega
      omega
    obtain ⟨Y, hYU, hYcard⟩ := Finset.exists_subset_card_eq hU_card
    refine ⟨(X, Y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ X),
        Finset.mem_powerset.mpr (Finset.subset_univ Y)⟩,
        Finset.disjoint_left.mpr fun a ha haY ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hYU haY)).1).2 ha, hlo, hYcard⟩,
      fun a ha b hb hadj ↦ ?_⟩
    have hb_diff := hYU hb; rw [Finset.mem_sdiff] at hb_diff
    exact hb_diff.2 ((R.mem_externalNeighborFinset_iff).mpr
      ⟨(Finset.mem_sdiff.mp hb_diff.1).2, a, ha, hadj⟩)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (prob_bipartite_empty_nat_mul_le (hcard n) (by omega : 1 ≤ n) (p n) P
      (fun xy hxy ↦ (Finset.mem_filter.mp hxy).2.1) (fun xy hxy ↦ ?_))
  obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hxy
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy_ge : (n : ℝ) / 5 ≤ (xy.2.card : ℝ) := by
    have hreal : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 5 * (n / 4))
    rw [h2]; linarith
  rw [hpn]
  calc
    (K / 10 : ℝ) * n = (K * n / (2 * lam n)) * ((n : ℝ) / 5) * (lam n / n) := by
      rw [div_mul_div_comm, div_mul_div_comm,
        show K * (n : ℝ) * (n : ℝ) * lam n = (K * (n : ℝ)) * ((n : ℝ) * lam n) by ring,
        show (2 * lam n) * 5 * (n : ℝ) = 10 * ((n : ℝ) * lam n) by ring,
        mul_div_mul_right _ _ (mul_pos hn_pos hlam_pos).ne']; ring
    _ ≤ (xy.1.card : ℝ) * (xy.2.card : ℝ) * (lam n / n) :=
      mul_le_mul (mul_le_mul h1.le hy_ge (by positivity) (by positivity)) le_rfl
        (by positivity) (by positivity)

/-- Property `(E3)` holds asymptotically almost surely in `G(V n, p n)`. -/
theorem claim_e3
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (η : ℝ) (hη : 0 < η)
    (α : ℕ → ℝ) (hα_zero : Tendsto α atTop (nhds 0))
    (hd_log : Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop)
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) :
    Tendsto (fun n ↦ (G(V n, p n)).real
      {R : SimpleGraph (V n) | HasExpansionPropE3 R})
      atTop (nhds 1) := by
  classical
  obtain ⟨_, _, hlam_atTop, hp_eq⟩ := expansion_asymp_eventually hη hα_zero hd_log hp
  let lam : ℕ → ℝ := fun n ↦ (1 + η) * Real.log (1 / α n)
  let r : ℕ → ℝ := fun n ↦ (lam n / 16 - 2 * Real.log 2) * n
  have hsub_tend : Tendsto (fun n : ℕ ↦ lam n / 16 - 2 * Real.log 2) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [(hlam_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 16)).eventually
      (eventually_ge_atTop (b + 2 * Real.log 2))] with n hn; linarith
  have hr : Tendsto r atTop atTop := by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [hsub_tend.eventually (eventually_ge_atTop (max b 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact (le_max_left b 1).trans ((mul_one (max b 1)).symm.trans_le
      (mul_le_mul hn h1n zero_le_one (le_trans (le_trans zero_le_one (le_max_right b 1)) hn)))
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (1 / 2 : ℝ) * r n := by
    filter_upwards [hsub_tend.eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_ge_atTop (1 : ℕ)] with n hn2 hn1
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_le_n : Real.log n ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < n))).trans (by linarith)
    have hr_ge : (2 : ℝ) * n ≤ r n := by dsimp [r]; nlinarith
    linarith
  refine tendsto_one_sub_of_compl_tendsto_zero (fun n ↦ G(V n, p n)) _
    (squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_nat_mul_exp_neg_zero hr hlog))
  filter_upwards [hlam_atTop.eventually (eventually_gt_atTop 0), hp_eq,
    eventually_ge_atTop (1 : ℕ)] with n hlam_pos hpn hn1
  let Q : Finset (Finset (V n) × Finset (V n)) :=
    ((Finset.univ : Finset (V n)).powerset ×ˢ (Finset.univ : Finset (V n)).powerset).filter
      fun xy ↦ Disjoint xy.1 xy.2 ∧ (n : ℝ) / 4 ≤ (xy.1.card : ℝ) ∧ (n : ℝ) / 4 ≤ (xy.2.card : ℝ)
  have hsub : ({R : SimpleGraph (V n) | HasExpansionPropE3 R})ᶜ ⊆
      {R : SimpleGraph (V n) | ∃ xy ∈ Q, ∀ a ∈ xy.1, ∀ b ∈ xy.2, ¬ R.Adj a b} := by
    intro R hR
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hasExpansionPropE3_def, hcard n,
      not_forall, not_exists, not_and] at hR
    obtain ⟨A, B, hdisj, hA, hB, hno⟩ := hR
    exact ⟨(A, B), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),
        Finset.mem_powerset.mpr (Finset.subset_univ B)⟩, hdisj, hA, hB⟩, hno⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((prob_bipartite_empty_nat_mul_le (hcard n) hn1 (p n) Q
      (fun xy hxy ↦ (Finset.mem_filter.mp hxy).2.1) (fun xy hxy ↦ ?_)).trans_eq
      (by rw [show -(lam n / 16 - 2 * Real.log 2) * (n : ℝ) = -r n by dsimp [r]; ring]))
  obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hxy
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [hpn]
  calc
    (lam n / 16 : ℝ) * n = ((n : ℝ) / 4) * ((n : ℝ) / 4) * (lam n / n) := by
      field_simp [hn_pos.ne']; ring
    _ ≤ (xy.1.card : ℝ) * (xy.2.card : ℝ) * (lam n / n) :=
      mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) le_rfl
        (by positivity) (by positivity)

/-- **Uniform random expansion lemma**: for any `η > 0`, there exists `K = K(η) > 0` such that
for any vertex sequence `V`, any `α n → 0` with `⌈α n * n⌉ / log n → ∞`, and
`p n = (1 + η) * log (1 / α n) / n` eventually, `G(V n, p n)` satisfies `(E1)`, `(E2)`, and `(E3)`
asymptotically almost surely. -/
theorem lem_expansion.{u}
    (η : ℝ) (hη : 0 < η) :
    ∃ K > (0 : ℝ),
      ∀ {V : ℕ → Type u} [∀ n, Fintype (V n)],
        (∀ n, Fintype.card (V n) = n) →
        ∀ (α : ℕ → ℝ), Tendsto α atTop (nhds 0) →
          Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop →
          ∀ (p : ℕ → unitInterval),
            (∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) →
            Tendsto (fun n ↦ (G(V n, p n)).real
              {R : SimpleGraph (V n) |
                HasExpansionPropE1 R K (Nat.ceil (α n * n)) ((1 + η) * Real.log (1 / α n)) ∧
                HasExpansionPropE2 R K ((1 + η) * Real.log (1 / α n)) ∧
                HasExpansionPropE3 R}) atTop (nhds 1) := by
  obtain ⟨K₁, hK₁, hE1⟩ := claim_e1.{u} η hη
  obtain ⟨K₂, hK₂, hE2⟩ := claim_e2.{u} η hη
  set K : ℝ := max K₁ K₂
  refine ⟨K, lt_of_lt_of_le hK₁ (le_max_left K₁ K₂),
    fun {V} _ hcard α hα_zero hd_log p hp ↦ ?_⟩
  have hE3 := claim_e3 hcard η hη α hα_zero hd_log p hp
  exact tendsto_inter_three_of_tendsto_one (fun n ↦ G(V n, p n))
    (fun n ↦ {R | HasExpansionPropE1 R K (Nat.ceil (α n * n)) ((1 + η) * Real.log (1 / α n))})
    (fun n ↦ {R | HasExpansionPropE2 R K ((1 + η) * Real.log (1 / α n))})
    (fun n ↦ {R | HasExpansionPropE3 R})
    (hE1 K (le_max_left K₁ K₂) hcard α hα_zero hd_log p hp)
    (hE2 K (le_max_right K₁ K₂) hcard α hα_zero hd_log p hp) hE3

/-- Concrete intended-domain inhabitation witness showing that `V n = Fin n`, `η = 1 / 2`, and
`α n = (Real.log (n + 4))⁻¹` satisfy all hypotheses and the conclusion of `lem_expansion`. -/
theorem lem_expansion_intended_witness :
    let η : ℝ := 1 / 2; let α : ℕ → ℝ := fun n ↦ (Real.log (n + 4))⁻¹
    ∃ p : ℕ → unitInterval,
      0 < η ∧
      Tendsto α atTop (nhds 0) ∧
      Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop ∧
      (∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n) ∧
      ∃ K > (0 : ℝ), Tendsto (fun n ↦ (G(Fin n, p n)).real
        {R : SimpleGraph (Fin n) |
          HasExpansionPropE1 R K (Nat.ceil (α n * n)) ((1 + η) * Real.log (1 / α n)) ∧
          HasExpansionPropE2 R K ((1 + η) * Real.log (1 / α n)) ∧
          HasExpansionPropE3 R}) atTop (nhds 1) := by
  let η : ℝ := 1 / 2; let α : ℕ → ℝ := fun n ↦ (Real.log (n + 4))⁻¹
  have hη : 0 < η := by norm_num
  have hlog4_gt1 : ∀ n : ℕ, 1 < Real.log ((n : ℝ) + 4) := fun n ↦ by
    have hexp : Real.exp 1 < (n : ℝ) + 4 := by
      linarith [Real.exp_one_lt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at hlog
  have hα_zero : Tendsto α atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hd_log : Tendsto (fun n ↦ (Nat.ceil (α n * n) : ℝ) / Real.log n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 32)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h4n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlogn_pos : 0 < Real.log n := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ n)]
    have hlog4_le : Real.log ((n : ℝ) + 4) ≤ 2 * Real.log n := by
      have h1 := Real.log_le_log (by positivity) (by nlinarith : (n : ℝ) + 4 ≤ (n : ℝ) ^ 2)
      rw [Real.log_pow] at h1; simpa using h1
    have hlogn_sq : (Real.log n) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hlogn_rpow : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4))
        rw [Real.log_rpow hn_pos] at h1; linarith
      have hsq : (Real.log n) ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogn_pos.le hlogn_rpow 2
      have hrpow_sq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    have hceil_ge : (n : ℝ) / (2 * Real.log n) ≤ (Nat.ceil (α n * n) : ℝ) :=
      (div_le_div_of_nonneg_left hn_pos.le (lt_trans zero_lt_one (hlog4_gt1 n)) hlog4_le).trans
        ((by dsimp [α]; ring : (n : ℝ) / Real.log ((n : ℝ) + 4) = α n * n).trans_le
          (Nat.le_ceil _))
    have hpos12 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    calc
      (1 / 32 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
        = ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) /
            (2 * (16 * (n : ℝ) ^ (1 / 2 : ℝ))) := by field_simp [hpos12.ne']; ring
      _ = (n : ℝ) / (2 * (16 * (n : ℝ) ^ (1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) / (2 * (Real.log n) ^ 2) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
      _ = ((n : ℝ) / (2 * Real.log n)) / Real.log n := by ring
      _ ≤ (Nat.ceil (α n * n) : ℝ) / Real.log n :=
          div_le_div_of_nonneg_right hceil_ge hlogn_pos.le
  let f : ℕ → ℝ := fun n ↦ (1 + η) * Real.log (1 / α n) / n
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp [f, α]; simp only [one_div, inv_inv]
    have hlog_pos : 0 < Real.log (Real.log ((n : ℝ) + 4)) := Real.log_pos (hlog4_gt1 n)
    positivity
  let p : ℕ → unitInterval := fun n ↦
    ⟨min (f n) 1, le_min (hf_nonneg n) zero_le_one, min_le_right _ _⟩
  have hf_zero : Tendsto f atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall hf_nonneg) ?_ (by
      simpa using ((tendsto_const_nhds (x := Real.log 5)).div_atTop
        tendsto_natCast_atTop_atTop |>.add (tendsto_log_div_self_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul (3 / 2 : ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : Real.log (Real.log ((n : ℝ) + 4)) ≤ Real.log ((n : ℝ) + 4) :=
      (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (hlog4_gt1 n))).trans (by linarith)
    have h2 : Real.log ((n : ℝ) + 4) ≤ Real.log 5 + Real.log n := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlog := Real.log_le_log (by positivity) (by linarith : (n : ℝ) + 4 ≤ 5 * (n : ℝ))
      rwa [Real.log_mul (by norm_num) hn_pos.ne'] at hlog
    dsimp [f, α, η]; simp only [one_div, inv_inv]
    have hnum : (1 + (2 : ℝ)⁻¹) * Real.log (Real.log ((n : ℝ) + 4)) ≤
        (3 / 2 : ℝ) * (Real.log 5 + Real.log n) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hn_pos.le
    linarith [show (3 / 2 : ℝ) * (Real.log 5 + Real.log n) / n =
      (3 / 2 : ℝ) * (Real.log 5 / n + Real.log n / n) by ring]
  have hp_ev : ∀ᶠ n in atTop, (p n : ℝ) = (1 + η) * Real.log (1 / α n) / n := by
    filter_upwards [hf_zero.eventually (eventually_le_nhds zero_lt_one)] with n hn1
    exact min_eq_left hn1
  obtain ⟨K, hK_pos, hK_tend⟩ := lem_expansion.{0} η hη
  exact ⟨p, hη, hα_zero, hd_log, hp_ev,
    K, hK_pos, hK_tend (V := fun n ↦ Fin n) Fintype.card_fin α hα_zero hd_log p hp_ev⟩

end MainTheorems

end Papers.arxiv_2605_29553
