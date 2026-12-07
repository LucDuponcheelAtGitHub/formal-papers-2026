module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "The Value of a Prompt: An
   LLM-Relative Kolmogorov-Complexity Approach", arXiv:2608.16438 (v2),
   https://arxiv.org/abs/2608.16438v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2608_16438.Defs

import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Output Intervals, Binary Programs, and Non-Thinking LLM-Relative Complexity

This module formalizes Definitions `\label{def:programs}`, and
`\label{def:measured}` of Section 2 of Rafael Pass, *"The Value of a Prompt:
An LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.terminatedLexLt`, `AutoregressiveLLM.cumProb`,
  `AutoregressiveLLM.outputInterval`: lexicographic order on `x ++ [EOS]` and output intervals
  `I_y(x) = [F_M(x | y), F_M(x | y) + P_M(x | y))`.
* `Papers.arxiv_2608_16438.progNat`, `natToProg`, `progLeftEndpoint`, `dyadicInterval`,
  `intervalProgK`, `AutoregressiveLLM.Forces`: binary programs `π ∈ {0, 1}^*`, dyadic intervals
  `D_π`, and output forcing.
* `Papers.arxiv_2608_16438.AutoregressiveLLM.progK`, `unpromptedProgK`, `progPromptVal`:
  program-based LLM-relative Kolmogorov complexity `K_M(x | y)` and prompt value `Val_M(p; z)`.
* `Papers.arxiv_2608_16438.AutoregressiveLLM.aprioriK`, `unpromptedAprioriK`, `aprioriPromptVal`:
  a-priori LLM-relative complexity `\widetilde{K}_M(z | y)` and measured prompt value
  `\widetilde{Val}_M(p; z)`.

## Source correspondence

* `prompt_value_final.tex`, Definition `\label{def:programs}`, and
  `\label{eq:dyadic}` (lines 517–536).
* `prompt_value_final.tex`, Definition `\label{def:KM}` (lines 561–572).
* `prompt_value_final.tex`, Definition `\label{def:measured}` (lines 609–620).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Function
open scoped ENNReal NNReal

/-- Lexicographic strict order `\bar x' < \bar x` on outputs `x', x ∈ Σ*` via their terminated
strings `x ++ [EOS]` under a fixed total order `ordΓ` on `Γ = NextToken Σ`. -/
def terminatedLexLt {Sigma : Type*} (ordΓ : LinearOrder (NextToken Sigma))
    (x' x : List Sigma) : Prop :=
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  terminatedSeq x' < terminatedSeq x

theorem terminatedLexLt_def {Sigma : Type*} (ordΓ : LinearOrder (NextToken Sigma))
    (x' x : List Sigma) :
    terminatedLexLt ordΓ x' x =
      (let _ : LinearOrder (NextToken Sigma) := ordΓ; terminatedSeq x' < terminatedSeq x) := by
  rfl

theorem terminatedLexLt_irrefl {Sigma : Type*} (ordΓ : LinearOrder (NextToken Sigma))
    (x : List Sigma) :
    ¬ terminatedLexLt ordΓ x x := by
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  exact lt_irrefl (terminatedSeq x)

theorem terminatedLexLt_trans {Sigma : Type*} (ordΓ : LinearOrder (NextToken Sigma))
    {a b c : List Sigma} :
    terminatedLexLt ordΓ a b → terminatedLexLt ordΓ b c → terminatedLexLt ordΓ a c := by
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  exact lt_trans

theorem terminatedLexLt_trichotomous {Sigma : Type*} (ordΓ : LinearOrder (NextToken Sigma))
    (a b : List Sigma) :
    terminatedLexLt ordΓ a b ∨ a = b ∨ terminatedLexLt ordΓ b a := by
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  rcases lt_trichotomy (terminatedSeq a) (terminatedSeq b) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (terminatedSeq_injective heq))
  · exact Or.inr (Or.inr hgt)

namespace AutoregressiveLLM

variable {Sigma : Type*} [Fintype Sigma] (M : AutoregressiveLLM Sigma)

/-- Cumulative probability `F_M(x | y) := ∑_{x' : \bar x' < \bar x} P_M(x' | y)`. -/
noncomputable def cumProb (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) : ℝ :=
  ∑' x' : {x' : List Sigma // terminatedLexLt ordΓ x' x}, (M.seqProb y x'.1).toReal

theorem cumProb_def (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) :
    M.cumProb ordΓ y x =
      ∑' x' : {x' : List Sigma // terminatedLexLt ordΓ x' x}, (M.seqProb y x'.1).toReal := by
  rfl

theorem summable_seqProb_toReal (y : List Sigma) :
    Summable (fun x : List Sigma ↦ (M.seqProb y x).toReal) := by
  have hne : (∑' x : List Sigma, M.seqProb y x) ≠ ⊤ := by
    rw [M.tsum_seqProb y]
    exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hne

theorem tsum_seqProb_toReal (y : List Sigma) :
    (∑' x : List Sigma, (M.seqProb y x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ M.seqProb_ne_top y x), M.tsum_seqProb y,
    ENNReal.toReal_one]

theorem cumProb_nonneg (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) :
    0 ≤ M.cumProb ordΓ y x :=
  tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg

private theorem tsum_subtype_mono_aux {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) {s t : Set ι} (hst : s ⊆ t) :
    (∑' i : s, f i.1) ≤ ∑' i : t, f i.1 := by
  rw [tsum_subtype s f, tsum_subtype t f]
  exact Summable.tsum_le_tsum
    (fun i ↦ Set.indicator_le_indicator_of_subset hst (fun _ ↦ hf0 _) i)
    (hf.indicator s) (hf.indicator t)

private theorem tsum_subtype_insert_aux {ι : Type*} {f : ι → ℝ} (hf : Summable f) {s : Set ι}
    {a : ι} (ha : a ∉ s) :
    (∑' x : ↑(insert a s), f x.1) = f a + ∑' x : s, f x.1 := by
  classical
  rw [tsum_subtype (insert a s) f, tsum_subtype s f]
  have hind :
      (insert a s).indicator f = fun x ↦ ({a} : Set ι).indicator f x + s.indicator f x := by
    ext z
    by_cases hza : z = a
    · subst hza
      simp [ha]
    · by_cases hzs : z ∈ s
      · simp [hza, hzs]
      · simp [hza, hzs]
  rw [hind, (hf.indicator {a}).tsum_add (hf.indicator s)]
  congr 1
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb]

theorem cumProb_add_seqProb_le_one (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) :
    M.cumProb ordΓ y x + (M.seqProb y x).toReal ≤ 1 := by
  classical
  let f : List Sigma → ℝ := fun z ↦ (M.seqProb y z).toReal
  have hsum : Summable f := M.summable_seqProb_toReal y
  let S : Set (List Sigma) := {x' | terminatedLexLt ordΓ x' x}
  have hx_not_mem : x ∉ S := terminatedLexLt_irrefl ordΓ x
  have hsub : (∑' x' : ↑(insert x S), f x'.1) ≤ ∑' x' : List Sigma, f x' := by
    rw [tsum_subtype (insert x S) f]
    refine Summable.tsum_le_tsum (fun z ↦ ?_) (hsum.indicator _) hsum
    by_cases hz : z ∈ insert x S
    · simp [hz]
    · simp [hz, f, ENNReal.toReal_nonneg]
  rw [show (∑' x' : List Sigma, f x') = 1 from M.tsum_seqProb_toReal y,
    tsum_subtype_insert_aux hsum hx_not_mem] at hsub
  rw [M.cumProb_def]
  exact (add_comm _ _).trans_le hsub

/-- Output interval `I_y(x) := [F_M(x | y), F_M(x | y) + P_M(x | y)) ⊆ [0, 1)`. -/
noncomputable def outputInterval (ordΓ : LinearOrder (NextToken Sigma))
    (y x : List Sigma) : Set ℝ :=
  Set.Ico (M.cumProb ordΓ y x) (M.cumProb ordΓ y x + (M.seqProb y x).toReal)

theorem outputInterval_def (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) :
    M.outputInterval ordΓ y x =
      Set.Ico (M.cumProb ordΓ y x) (M.cumProb ordΓ y x + (M.seqProb y x).toReal) := by
  rfl

theorem outputInterval_subset_Ico_zero_one (ordΓ : LinearOrder (NextToken Sigma))
    (y x : List Sigma) :
    M.outputInterval ordΓ y x ⊆ Set.Ico (0 : ℝ) 1 := by
  intro r ⟨hr1, hr2⟩
  exact ⟨(M.cumProb_nonneg ordΓ y x).trans hr1,
    hr2.trans_le (M.cumProb_add_seqProb_le_one ordΓ y x)⟩

theorem pairwise_disjoint_outputInterval (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma) :
    Pairwise (Disjoint on (M.outputInterval ordΓ y)) := by
  classical
  intro x₁ x₂ hne
  rw [Function.onFun]
  have hdisj_lt : ∀ {a b : List Sigma}, terminatedLexLt ordΓ a b →
      Disjoint (M.outputInterval ordΓ y a) (M.outputInterval ordΓ y b) := by
    intro a b hlt
    rw [outputInterval, outputInterval, Set.Ico_disjoint_Ico]
    let f : List Sigma → ℝ := fun z ↦ (M.seqProb y z).toReal
    have hsum : Summable f := M.summable_seqProb_toReal y
    let S₁ : Set (List Sigma) := {x' | terminatedLexLt ordΓ x' a}
    let S₂ : Set (List Sigma) := {x' | terminatedLexLt ordΓ x' b}
    have ha_not : a ∉ S₁ := terminatedLexLt_irrefl ordΓ a
    have hinc : insert a S₁ ⊆ S₂ := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact hlt
      · exact terminatedLexLt_trans ordΓ hz' hlt
    have hle : (∑' z : ↑(insert a S₁), f z.1) ≤ ∑' z : S₂, f z.1 :=
      tsum_subtype_mono_aux hsum (fun _ ↦ ENNReal.toReal_nonneg) hinc
    rw [tsum_subtype_insert_aux hsum ha_not, add_comm] at hle
    exact (min_le_left _ _).trans (hle.trans (le_max_right _ _))
  rcases terminatedLexLt_trichotomous ordΓ x₁ x₂ with hlt | rfl | hgt
  · exact hdisj_lt hlt
  · exact (hne rfl).elim
  · exact (hdisj_lt hgt).symm

end AutoregressiveLLM

/-- Binary integer value `N(π) := ∑_{j=1}^m π_j 2^{m - j}` of a binary program `π ∈ {0, 1}^*`. -/
def progNat : List Bool → ℕ
  | [] => 0
  | b :: π => cond b (2 ^ π.length) 0 + progNat π

@[simp]
theorem progNat_nil : progNat [] = 0 := by
  rfl

@[simp]
theorem progNat_cons (b : Bool) (π : List Bool) :
    progNat (b :: π) = cond b (2 ^ π.length) 0 + progNat π := by
  rfl

theorem progNat_lt_two_pow : ∀ π : List Bool, progNat π < 2 ^ π.length
  | [] => by simp
  | false :: π => by
    simp only [progNat_cons, Bool.cond_false, zero_add, List.length_cons, pow_succ']
    have := progNat_lt_two_pow π
    omega
  | true :: π => by
    simp only [progNat_cons, Bool.cond_true, List.length_cons, pow_succ']
    have := progNat_lt_two_pow π
    omega

theorem progNat_append (π₁ π₂ : List Bool) :
    progNat (π₁ ++ π₂) = progNat π₁ * 2 ^ π₂.length + progNat π₂ := by
  induction π₁ with
  | nil => simp
  | cons b π₁ ih =>
    cases b <;> simp [ih, pow_add, add_mul, add_assoc]

/-- Construct a binary program `π ∈ {0, 1}^m` of exact length `m` with `progNat π = k` whenever
`k < 2^m`. -/
def natToProg : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, k => decide (2 ^ m ≤ k % 2 ^ (m + 1)) :: natToProg m (k % 2 ^ m)

@[simp]
theorem length_natToProg : ∀ (m k : ℕ), (natToProg m k).length = m
  | 0, _ => rfl
  | m + 1, k => by simp [natToProg, length_natToProg m]

theorem progNat_natToProg : ∀ (m k : ℕ), k < 2 ^ m → progNat (natToProg m k) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0; rfl
  | m + 1, k, hk => by
    rw [natToProg, progNat_cons, length_natToProg, Nat.mod_eq_of_lt hk]
    have hmod : k % 2 ^ m < 2 ^ m := Nat.mod_lt k (by positivity)
    rw [progNat_natToProg m (k % 2 ^ m) hmod]
    by_cases hge : 2 ^ m ≤ k
    · simp only [hge, decide_true, Bool.cond_true]
      have hlt2 : k - 2 ^ m < 2 ^ m := by
        have : k < 2 ^ m + 2 ^ m := by simpa [pow_succ', two_mul] using hk
        omega
      have hmod_eq : k % 2 ^ m = k - 2 ^ m := by
        have hk_eq : k = (k - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [hk_eq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      omega
    · simp only [hge, decide_false, Bool.cond_false, zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_not_le hge)

/-- Left endpoint `ω_π := N(π) / 2^{|π|}` of the dyadic interval `D_π`. -/
noncomputable def progLeftEndpoint (π : List Bool) : ℝ :=
  (progNat π : ℝ) / (2 : ℝ) ^ π.length

theorem progLeftEndpoint_def (π : List Bool) :
    progLeftEndpoint π = (progNat π : ℝ) / (2 : ℝ) ^ π.length := by
  rfl

/-- Dyadic interval `D_π := [N(π) / 2^m, (N(π) + 1) / 2^m)` associated with a binary program
`π ∈ {0, 1}^*` of length `m = |π|`. -/
noncomputable def dyadicInterval (π : List Bool) : Set ℝ :=
  Set.Ico ((progNat π : ℝ) / (2 : ℝ) ^ π.length)
    (((progNat π : ℝ) + 1) / (2 : ℝ) ^ π.length)

theorem dyadicInterval_def (π : List Bool) :
    dyadicInterval π =
      Set.Ico ((progNat π : ℝ) / (2 : ℝ) ^ π.length)
        (((progNat π : ℝ) + 1) / (2 : ℝ) ^ π.length) := by
  rfl

@[simp]
theorem dyadicInterval_nil : dyadicInterval [] = Set.Ico (0 : ℝ) 1 := by
  simp [dyadicInterval]

theorem progLeftEndpoint_mem_dyadicInterval (π : List Bool) :
    progLeftEndpoint π ∈ dyadicInterval π := by
  rw [progLeftEndpoint, dyadicInterval]
  refine ⟨le_rfl, ?_⟩
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

theorem dyadicInterval_subset_Ico_zero_one (π : List Bool) :
    dyadicInterval π ⊆ Set.Ico (0 : ℝ) 1 := by
  intro r ⟨hr1, hr2⟩
  have hlt : (progNat π : ℝ) + 1 ≤ (2 : ℝ) ^ π.length := by
    exact_mod_cast Nat.succ_le_of_lt (progNat_lt_two_pow π)
  refine ⟨(div_nonneg (Nat.cast_nonneg _) (by positivity)).trans hr1, hr2.trans_le ?_⟩
  exact (div_le_one (by positivity)).mpr hlt

/-- Minimum binary-program length `K(J) := min { |π| : D_π ⊆ J } ∈ ℕ∞` for any subset `J ⊆ ℝ`,
with value `⊤` if no dyadic program interval lies inside `J`. -/
noncomputable def intervalProgK (J : Set ℝ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ π : List Bool, dyadicInterval π ⊆ J ∧ n = (π.length : ℕ∞)}

theorem intervalProgK_def (J : Set ℝ) :
    intervalProgK J =
      sInf {n : ℕ∞ | ∃ π : List Bool, dyadicInterval π ⊆ J ∧ n = (π.length : ℕ∞)} := by
  rfl

namespace AutoregressiveLLM

variable {Sigma : Type*} [Fintype Sigma] (M : AutoregressiveLLM Sigma)

/-- A binary program `π` **forces** output `x` under context `y` (with respect to token order
`ordΓ`) if `D_π ⊆ I_y(x)`. -/
def Forces (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) (π : List Bool) : Prop :=
  dyadicInterval π ⊆ M.outputInterval ordΓ y x

theorem forces_def (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) (π : List Bool) :
    M.Forces ordΓ y x π = (dyadicInterval π ⊆ M.outputInterval ordΓ y x) := by
  rfl

@[simp]
theorem forces_iff (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) (π : List Bool) :
    M.Forces ordΓ y x π ↔ dyadicInterval π ⊆ M.outputInterval ordΓ y x := by
  rfl

/-- Program-based LLM-relative Kolmogorov complexity `K_M(x | y) := min { |π| : D_π ⊆ I_y(x) }`,
valued in `ℝ≥0∞` (`⊤` when no forcing program exists; `\label{def:KM}`). -/
noncomputable def progK (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) : ℝ≥0∞ :=
  (intervalProgK (M.outputInterval ordΓ y x) : ℝ≥0∞)

theorem progK_def (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma) :
    M.progK ordΓ y x = (intervalProgK (M.outputInterval ordΓ y x) : ℝ≥0∞) := by
  rfl

/-- Unprompted program-based LLM-relative complexity `K_M(x) := K_M(x | ε)`. -/
noncomputable def unpromptedProgK (ordΓ : LinearOrder (NextToken Sigma)) (x : List Sigma) :
    ℝ≥0∞ :=
  M.progK ordΓ [] x

theorem unpromptedProgK_def (ordΓ : LinearOrder (NextToken Sigma)) :
    M.unpromptedProgK ordΓ = M.progK ordΓ [] := by
  rfl

@[simp]
theorem unpromptedProgK_apply (ordΓ : LinearOrder (NextToken Sigma)) (x : List Sigma) :
    M.unpromptedProgK ordΓ x = M.progK ordΓ [] x := by
  rfl

/-- Non-thinking program-based prompt value `Val_M(p; z) := K_M(z) - K_M(z | p)`,
valued in `ℝ` when both complexities are finite. -/
noncomputable def progPromptVal (ordΓ : LinearOrder (NextToken Sigma))
    (p z : List Sigma) : ℝ :=
  (M.unpromptedProgK ordΓ z).toReal - (M.progK ordΓ p z).toReal

theorem progPromptVal_def (ordΓ : LinearOrder (NextToken Sigma)) (p z : List Sigma) :
    M.progPromptVal ordΓ p z =
      (M.unpromptedProgK ordΓ z).toReal - (M.progK ordΓ p z).toReal := by
  rfl

/-- A-priori LLM-relative complexity `\widetilde{K}_M(z | y) := -log₂ P_M(z | y)`, taking value
`⊤` (`∞`) when `P_M(z | y) = 0`. -/
noncomputable def aprioriK (y z : List Sigma) : ℝ≥0∞ :=
  negLog2ENNReal (M.seqProb y z)

theorem aprioriK_def (y z : List Sigma) :
    M.aprioriK y z = negLog2ENNReal (M.seqProb y z) := by
  rfl

@[simp]
theorem aprioriK_eq_top_iff {y z : List Sigma} :
    M.aprioriK y z = ⊤ ↔ M.seqProb y z = 0 :=
  negLog2ENNReal_eq_top_iff

theorem aprioriK_ne_top_iff {y z : List Sigma} :
    M.aprioriK y z ≠ ⊤ ↔ M.seqProb y z ≠ 0 :=
  negLog2ENNReal_ne_top_iff

theorem toReal_aprioriK {y z : List Sigma} (hz : 0 < M.seqProb y z) :
    (M.aprioriK y z).toReal = -Real.logb 2 (M.seqProb y z).toReal :=
  toReal_negLog2ENNReal hz.ne' (M.seqProb_le_one y z)

/-- Unprompted a-priori LLM-relative complexity `\widetilde{K}_M(z) := \widetilde{K}_M(z | ε)`. -/
noncomputable def unpromptedAprioriK (z : List Sigma) : ℝ≥0∞ :=
  M.aprioriK [] z

theorem unpromptedAprioriK_def :
    M.unpromptedAprioriK = M.aprioriK [] := by
  rfl

@[simp]
theorem unpromptedAprioriK_apply (z : List Sigma) :
    M.unpromptedAprioriK z = M.aprioriK [] z := by
  rfl

/-- Non-thinking a-priori prompt value `\widetilde{Val}_M(p; z) := \widetilde{K}_M(z) -
\widetilde{K}_M(z | p)`, valued in `ℝ` when `z` has positive probability
under both `ε` and `p`. -/
noncomputable def aprioriPromptVal (p z : List Sigma) : ℝ :=
  (M.unpromptedAprioriK z).toReal - (M.aprioriK p z).toReal

theorem aprioriPromptVal_def (p z : List Sigma) :
    M.aprioriPromptVal p z =
      (M.unpromptedAprioriK z).toReal - (M.aprioriK p z).toReal := by
  rfl

end AutoregressiveLLM

end Papers.arxiv_2608_16438
