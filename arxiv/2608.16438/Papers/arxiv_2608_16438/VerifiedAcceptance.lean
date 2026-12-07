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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_16438.ThinkingSemantics

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Canonical Targets and Verified Acceptance

This module formalizes Subsection 3.5 of Rafael Pass, *"The Value of a
Prompt: An LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.VerdictToken`, `accToken`, `rejToken`, `verdictBaseTokens`,
  `verdictNextProb`, `verdictLLM`, `verdictThinkingLLM`: verdict-augmented thinking machine
  extending a thinking LLM `M` with deterministic `ACC`/`REJ` emission for a predicate
  `V : List Σ → Bool`.
* `Papers.arxiv_2608_16438.verdictThinkingLLM_outputStageProb_accToken`,
  `verdictThinkingLLM_rolloutPMF_map_inl`: exact deterministic output-stage verdict law and
  rollout pushforward invariance.
* `Papers.arxiv_2608_16438.acceptanceCost`, `one_le_acceptanceCost`,
  `acceptanceCost_eq_finset_inf_Iic`, `verdict_aprioriKt_eq_log2_acceptanceCost`,
  `verdict_pKtt_eq_log2_quantile`, `verdict_promptVal_eq_logb_ratio`: acceptance cost `C_y(H)` and
  exact logarithmic acceptance-cost identities for `\widetilde{Kt}`, `\pKtt`, and
  `\widetilde{\mathrm{Val}}` on `ACC`.

## Source correspondence

* `prompt_value_final.tex`, Subsection `\label{sec:canonical}` (lines 982–1012).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Subsection 3.5: Canonical Targets & Verified Acceptance -/

/-- Extended token alphabet `Σ ⊕ Bool` (`Σ ∪ {ACC, REJ}`) for the verdict-augmented thinking
machine of `\label{sec:canonical}` (`prompt_value_final.tex`, lines 988–993). -/
abbrev VerdictToken (Sigma : Type*) : Type _ := Sum Sigma Bool

/-- Canonical acceptance verdict token `ACC` (`Sum.inr true`). -/
abbrev accToken {Sigma : Type*} : VerdictToken Sigma := Sum.inr true

/-- Canonical rejection verdict token `REJ` (`Sum.inr false`). -/
abbrev rejToken {Sigma : Type*} : VerdictToken Sigma := Sum.inr false

/-- Extract the underlying base-alphabet transcript `raw : List Sigma` when a `VerdictToken Sigma`
context `c` contains no verdict tokens (`ACC`/`REJ`), or `none` if a verdict token appeared. -/
def verdictBaseTokens {Sigma : Type*} : List (VerdictToken Sigma) → Option (List Sigma)
  | [] => some []
  | Sum.inl a :: cs => (verdictBaseTokens cs).map (a :: ·)
  | Sum.inr _ :: _ => none

section VerdictMachine

private theorem verdictBaseTokens_map_inl {Sigma : Type*} :
    ∀ xs : List Sigma, verdictBaseTokens (xs.map Sum.inl) = some xs
  | [] => rfl
  | a :: xs => by simp [verdictBaseTokens, verdictBaseTokens_map_inl xs]

private theorem verdictBaseTokens_eq_some_iff {Sigma : Type*} {c : List (VerdictToken Sigma)}
    {xs : List Sigma} : verdictBaseTokens c = some xs ↔ c = xs.map Sum.inl := by
  induction c generalizing xs with
  | nil => simp only [verdictBaseTokens, Option.some.injEq]
           exact ⟨fun h ↦ by subst h; rfl, fun h ↦ (List.map_eq_nil_iff.mp h.symm).symm⟩
  | cons tok cs ih =>
    cases tok with
    | inl a =>
      simp only [verdictBaseTokens, Option.map_eq_some_iff]
      refine ⟨fun ⟨ys, hys, h⟩ ↦ by rw [← h, ih.mp hys]; rfl, fun h ↦ ?_⟩
      cases xs <;> simp_all
    | inr _ =>
      simp only [verdictBaseTokens, reduceCtorEq, false_iff]; intro h; cases xs <;> simp at h

/-- Next-token distribution of the verdict-extended machine (`\label{sec:canonical}`,
lines 988–993):
- on a pure base-token context `raw.map Sum.inl` with `eot ∉ raw`, transitions identically to
  `M.model.nextProb raw` pushed forward to `VerdictToken Sigma`;
- immediately after `EOT` (`(pre ++ [eot]).map Sum.inl`), deterministically emits `ACC` if
  `V pre = true` and `REJ` otherwise;
- on any post-verdict or invalid post-`EOT` context, deterministically emits `EOS` (`none`). -/
noncomputable def verdictNextProb {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (c : List (VerdictToken Sigma)) : PMF (NextToken (VerdictToken Sigma)) :=
  match verdictBaseTokens c with
  | none => PMF.pure none
  | some raw =>
    if M.eot ∉ raw then PMF.map (Option.map Sum.inl) (M.model.nextProb raw)
    else if raw.getLast? = some M.eot then PMF.pure (some (Sum.inr (V raw.dropLast)))
    else PMF.pure none

theorem verdictNextProb_def {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) (c : List (VerdictToken Sigma)) :
    verdictNextProb M V c =
      match verdictBaseTokens c with
      | none => PMF.pure none
      | some raw =>
        if M.eot ∉ raw then PMF.map (Option.map Sum.inl) (M.model.nextProb raw)
        else if raw.getLast? = some M.eot then PMF.pure (some (Sum.inr (V raw.dropLast)))
        else PMF.pure none := by rfl

private theorem pmf_map_option_inl_apply {Sigma : Type*} (p : PMF (NextToken Sigma))
    (t : NextToken (VerdictToken Sigma)) :
    (PMF.map (Option.map (Sum.inl : Sigma → VerdictToken Sigma)) p) t =
      match t with
      | none => p none
      | some (Sum.inl a) => p (some a)
      | some (Sum.inr _) => 0 := by
  rw [PMF.map_apply]; rcases t with _ | (a | b)
  · rw [tsum_eq_single none] <;> [simp; rintro (_ | _) hne <;> simp_all]
  · rw [tsum_eq_single (some a)] <;>
      [simp; rintro (_ | x) hne <;> [simp; simp [show a ≠ x from fun h ↦ hne (by simp [h])]]]
  · exact tsum_eq_zero_iff.mpr fun x ↦ by cases x <;> simp

private theorem verdictNextProb_map_inl {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {raw : List Sigma} (h : M.eot ∉ raw) :
    verdictNextProb M V (raw.map Sum.inl) =
      PMF.map (Option.map Sum.inl) (M.model.nextProb raw) := by
  rw [verdictNextProb_def, verdictBaseTokens_map_inl]; simp [h]

private theorem verdictNextProb_append_eot {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) (pre : List Sigma) :
    verdictNextProb M V ((pre ++ [M.eot]).map Sum.inl) = PMF.pure (some (Sum.inr (V pre))) := by
  rw [verdictNextProb_def, verdictBaseTokens_map_inl]; simp

private theorem verdictNextProb_append_inr {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) (c : List (VerdictToken Sigma)) (b : Bool) :
    verdictNextProb M V (c ++ [Sum.inr b]) = PMF.pure none := by
  have hnone : verdictBaseTokens (c ++ [Sum.inr b]) = none := by
    by_contra hne; obtain ⟨xs, hxs⟩ := Option.ne_none_iff_exists'.mp hne
    have hm : (Sum.inr b : VerdictToken Sigma) ∈ xs.map Sum.inl :=
      verdictBaseTokens_eq_some_iff.mp hxs ▸ by simp
    simp at hm
  rw [verdictNextProb_def, hnone]

private theorem rawSeqProb_pure_none {α : Type*} (nextP : List α → PMF (NextToken α))
    {c : List α} (hc : nextP c = PMF.pure none) (x : List α) :
    rawSeqProb nextP c x = if x = [] then 1 else 0 := by
  cases x <;> [rw [rawSeqProb_nil, hc]; rw [rawSeqProb_cons, hc]] <;> simp

private theorem rawSeqProb_verdict_case2 {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {c : List (VerdictToken Sigma)} {b : Bool}
    (hc : verdictNextProb M V c = PMF.pure (some (Sum.inr b))) (x : List (VerdictToken Sigma)) :
    rawSeqProb (verdictNextProb M V) c x = if x = [Sum.inr b] then 1 else 0 := by
  rcases x with _ | ⟨tok, xs⟩
  · rw [rawSeqProb_nil, hc]; simp
  · rw [rawSeqProb_cons, hc]; by_cases htok : tok = Sum.inr b
    · subst htok; rw [PMF.pure_apply_self, one_mul,
        rawSeqProb_pure_none _ (verdictNextProb_append_inr M V c b) xs]
      by_cases hxs : xs = [] <;> simp [hxs]
    · simp [PMF.pure_apply, show some tok ≠ some (Sum.inr b) from fun h ↦ htok (Option.some.inj h),
        htok]

private theorem rawSeqProb_verdict_active_classify {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool) :
    ∀ (x : List (VerdictToken Sigma)) {y₀ : List Sigma}, M.eot ∉ y₀ →
      (∃ H : List Sigma, M.eot ∉ H ∧ x = H.map Sum.inl) ∨
        (∃ H : List Sigma, M.eot ∉ H ∧
          x = H.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (y₀ ++ H))]) ∨
        rawSeqProb (verdictNextProb M V) (y₀.map Sum.inl) x = 0
  | [], _, _ => Or.inl ⟨[], List.not_mem_nil, rfl⟩
  | Sum.inr _ :: _, _, hy₀ => Or.inr <| Or.inr <| by
    rw [rawSeqProb_cons, verdictNextProb_map_inl M V hy₀, pmf_map_option_inl_apply, zero_mul]
  | Sum.inl a :: xs, y₀, hy₀ => by
    have hctx : y₀.map (Sum.inl : Sigma → VerdictToken Sigma) ++ [Sum.inl a] =
        (y₀ ++ [a]).map Sum.inl := by simp
    by_cases ha : a = M.eot
    · subst ha; by_cases hxs : xs = [Sum.inr (V y₀)]
      · subst hxs; exact Or.inr (Or.inl ⟨[], List.not_mem_nil, by simp⟩)
      · exact Or.inr <| Or.inr <| by
          rw [rawSeqProb_cons, hctx,
            rawSeqProb_verdict_case2 M V (verdictNextProb_append_eot M V y₀) xs,
            ite_eq_right_iff.mpr fun hp ↦ (hxs hp).elim, mul_zero]
    · have hy₀' : M.eot ∉ y₀ ++ [a] := by simp [hy₀, Ne.symm ha]
      rcases rawSeqProb_verdict_active_classify M V xs hy₀' with
        ⟨H', hH', rfl⟩ | ⟨H', hH', rfl⟩ | hz
      · exact Or.inl ⟨a :: H', by simp [Ne.symm ha, hH'], rfl⟩
      · exact Or.inr (Or.inl ⟨a :: H', by simp [Ne.symm ha, hH'], by simp [List.append_assoc]⟩)
      · exact Or.inr (Or.inr (by rw [rawSeqProb_cons, hctx, hz, mul_zero]))

private theorem rawPrefixProb_verdict_map_inl {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {y₀ H : List Sigma}
    (hy₀ : M.eot ∉ y₀) (hH : M.eot ∉ H) :
    rawPrefixProb (verdictNextProb M V) (y₀.map Sum.inl) (H.map Sum.inl) =
      ∏ i : Fin H.length, M.model.nextProb (y₀ ++ H.take i.1) (some (H.get i)) := by
  let e : Fin H.length ≃ Fin (H.map (Sum.inl : Sigma → VerdictToken Sigma)).length :=
    finCongr (by simp)
  rw [rawPrefixProb_def, ← Equiv.prod_comp e]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have htake : M.eot ∉ y₀ ++ H.take i.1 := by
    simp only [List.mem_append, not_or]; exact ⟨hy₀, fun hm ↦ hH (List.mem_of_mem_take hm)⟩
  rw [show y₀.map (Sum.inl : Sigma → VerdictToken Sigma) ++ (H.map Sum.inl).take (e i).1 =
      (y₀ ++ H.take i.1).map Sum.inl by simp [e, List.map_take],
    show (H.map (Sum.inl : Sigma → VerdictToken Sigma)).get (e i) = Sum.inl (H.get i) by simp [e],
    verdictNextProb_map_inl M V htake, pmf_map_option_inl_apply]

private theorem rawSeqProb_verdict_famB {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) :
    ∀ (H : List Sigma) {y₀ : List Sigma}, M.eot ∉ y₀ → M.eot ∉ H →
      rawSeqProb (verdictNextProb M V) (y₀.map Sum.inl)
          (H.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (y₀ ++ H))]) =
        (∏ i : Fin H.length, M.model.nextProb (y₀ ++ H.take i.1) (some (H.get i))) *
          M.model.nextProb (y₀ ++ H) (some M.eot)
  | [], y₀, hy₀, _ => by
    rw [List.map_nil, List.nil_append, rawSeqProb_cons, verdictNextProb_map_inl M V hy₀,
      pmf_map_option_inl_apply,
      show y₀.map (Sum.inl : Sigma → VerdictToken Sigma) ++ [Sum.inl M.eot] =
        (y₀ ++ [M.eot]).map Sum.inl by simp,
      rawSeqProb_verdict_case2 M V (verdictNextProb_append_eot M V y₀)]; simp
  | a :: H', y₀, hy₀, hH => by
    rw [List.map_cons, List.cons_append, rawSeqProb_cons, verdictNextProb_map_inl M V hy₀,
      pmf_map_option_inl_apply,
      show y₀.map (Sum.inl : Sigma → VerdictToken Sigma) ++ [Sum.inl a] =
        (y₀ ++ [a]).map Sum.inl by simp,
      show y₀ ++ (a :: H') = (y₀ ++ [a]) ++ H' by simp [List.append_assoc],
      rawSeqProb_verdict_famB M V H' (by simp [hy₀, show M.eot ≠ a from fun h ↦ hH (by simp [h])])
        (fun h ↦ hH (by simp [h])),
      prod_cons_step (fun c b ↦ M.model.nextProb c (some b)) y₀ a H', mul_assoc]

private theorem tsum_verdict_active_split {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {y₀ : List Sigma} (hy₀ : M.eot ∉ y₀)
    (w : List (VerdictToken Sigma) → ℝ≥0∞) :
    (∑' x : List (VerdictToken Sigma), w x * rawSeqProb (verdictNextProb M V) (y₀.map Sum.inl) x) =
      ∑' H : {H : List Sigma // M.eot ∉ H},
        (w (H.1.map Sum.inl) *
            rawSeqProb (verdictNextProb M V) (y₀.map Sum.inl) (H.1.map Sum.inl) +
          w (H.1.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (y₀ ++ H.1))]) *
            rawSeqProb (verdictNextProb M V) (y₀.map Sum.inl)
              (H.1.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (y₀ ++ H.1))])) := by
  classical
  let g := fun x ↦ w x * rawSeqProb (verdictNextProb M V) (y₀.map Sum.inl) x
  let famA : {H : List Sigma // M.eot ∉ H} → List (VerdictToken Sigma) := fun H ↦ H.1.map Sum.inl
  let famB : {H : List Sigma // M.eot ∉ H} → List (VerdictToken Sigma) :=
    fun H ↦ H.1.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (y₀ ++ H.1))]
  have hA : Function.Injective famA := fun _ _ h ↦
    Subtype.ext ((List.map_injective_iff.mpr Sum.inl_injective) h)
  have hB : Function.Injective famB := fun H₁ H₂ h ↦ by
    have hd := congr_arg (fun l ↦ (l.reverse.drop 2).reverse) h
    simp only [famB, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.drop_succ_cons, List.drop_zero, List.reverse_reverse] at hd
    exact Subtype.ext ((List.map_injective_iff.mpr Sum.inl_injective) hd)
  have hdisj : Disjoint (Set.range famA) (Set.range famB) := Set.disjoint_left.mpr fun _ ⟨H₁, h1⟩
      ⟨H₂, h2⟩ ↦ by
    have hm : (Sum.inr (V (y₀ ++ H₂.1)) : VerdictToken Sigma) ∈ H₁.1.map Sum.inl := by
      dsimp only [famA, famB] at h1 h2; rw [h1, ← h2]; simp
    simp at hm
  have hsplit : ∀ x, g x = (Set.range famA).indicator g x + (Set.range famB).indicator g x := by
    intro x; by_cases hxA : x ∈ Set.range famA
    · simp [hxA, Set.disjoint_left.mp hdisj hxA]
    · by_cases hxB : x ∈ Set.range famB
      · simp [hxA, hxB]
      · simp only [hxA, hxB, not_false_eq_true, Set.indicator_of_notMem, add_zero]
        rcases rawSeqProb_verdict_active_classify M V x hy₀ with
          ⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩ | hz <;>
          [exact (hxA ⟨⟨H, hH⟩, rfl⟩).elim; exact (hxB ⟨⟨H, hH⟩, rfl⟩).elim; simp [g, hz]]
  change (∑' x, g x) = _
  rw [tsum_congr hsplit, tsum_add, ← tsum_subtype (Set.range famA) g,
    ← tsum_subtype (Set.range famB) g, ← Equiv.tsum_eq (Equiv.ofInjective famA hA),
    ← Equiv.tsum_eq (Equiv.ofInjective famB hB), ← tsum_add]; rfl

private theorem verdict_rawSeqProb_props {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) (c₀ : List (VerdictToken Sigma)) :
    (∑' x : List (VerdictToken Sigma), rawSeqProb (verdictNextProb M V) c₀ x) = 1 ∧
      (∑' x : List (VerdictToken Sigma),
        (x.length : ℝ≥0∞) * rawSeqProb (verdictNextProb M V) c₀ x) < ⊤ := by
  have hpure : verdictNextProb M V c₀ = PMF.pure none →
      (∑' x : List (VerdictToken Sigma), rawSeqProb (verdictNextProb M V) c₀ x) = 1 ∧
        (∑' x : List (VerdictToken Sigma),
          (x.length : ℝ≥0∞) * rawSeqProb (verdictNextProb M V) c₀ x) < ⊤ := fun hp ↦ by
    simp_rw [rawSeqProb_pure_none (verdictNextProb M V) hp]
    exact ⟨by rw [tsum_eq_single []] <;> simp +contextual,
      by rw [tsum_eq_single []] <;> simp +contextual⟩
  cases hparse : verdictBaseTokens c₀ with
  | none => apply hpure; rw [verdictNextProb_def, hparse]
  | some raw =>
    by_cases hnot : M.eot ∉ raw
    · rcases verdictBaseTokens_eq_some_iff.mp hparse with rfl
      have hterm : ∀ H : {H : List Sigma // M.eot ∉ H},
          rawSeqProb (verdictNextProb M V) (raw.map Sum.inl) (H.1.map Sum.inl) +
            rawSeqProb (verdictNextProb M V) (raw.map Sum.inl)
              (H.1.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (raw ++ H.1))]) =
          M.rolloutProb raw H.1 := fun H ↦ by
        rw [rawSeqProb_def, rawPrefixProb_verdict_map_inl M V hnot H.2,
          show raw.map (Sum.inl : Sigma → VerdictToken Sigma) ++ H.1.map Sum.inl =
            (raw ++ H.1).map Sum.inl by simp,
          verdictNextProb_map_inl M V (by simp [hnot, H.2]), pmf_map_option_inl_apply,
          rawSeqProb_verdict_famB M V H.1 hnot H.2, M.rolloutProb_eq_prod_of_not_mem raw H.1 H.2,
          add_comm, mul_add]
      refine ⟨?_, ?_⟩
      · have h1 := tsum_verdict_active_split M V hnot (fun _ ↦ 1)
        simp only [one_mul, hterm] at h1; rw [h1]
        change (∑' H : ↑{H : List Sigma | M.eot ∉ H}, M.rolloutProb raw H.1) = 1
        rw [tsum_subtype {H : List Sigma | M.eot ∉ H} (M.rolloutProb raw), ← M.tsum_rolloutProb raw]
        exact tsum_congr fun H ↦ by
          by_cases hH : M.eot ∉ H
          · simp [hH]
          · simp [hH, M.rolloutProb_eq_zero_of_mem_eot (not_not.mp hH)]
      · rw [tsum_verdict_active_split M V hnot (fun x ↦ (x.length : ℝ≥0∞))]
        have hlen_le : ∀ H : {H : List Sigma // M.eot ∉ H},
            (((H.1.map (Sum.inl : Sigma → VerdictToken Sigma)).length : ℝ≥0∞) *
                rawSeqProb (verdictNextProb M V) (raw.map Sum.inl) (H.1.map Sum.inl) +
              ((H.1.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (raw ++ H.1))]).length : ℝ≥0∞) *
                rawSeqProb (verdictNextProb M V) (raw.map Sum.inl)
                  (H.1.map Sum.inl ++ [Sum.inl M.eot, Sum.inr (V (raw ++ H.1))])) ≤
            ((H.1.length : ℝ≥0∞) + 2) * M.rolloutProb raw H.1 := fun H ↦ by
          have hlen1 : ((H.1.map (Sum.inl : Sigma → VerdictToken Sigma)).length : ℝ≥0∞) =
              H.1.length := by simp
          have hlen2 : ((H.1.map (Sum.inl : Sigma → VerdictToken Sigma) ++
              [Sum.inl M.eot, Sum.inr (V (raw ++ H.1))]).length : ℝ≥0∞) =
              (H.1.length : ℝ≥0∞) + 2 := by simp
          rw [← hterm H, mul_add, hlen1, hlen2]
          gcongr; exact le_self_add
        refine ((tsum_le_tsum hlen_le).trans (tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun H ↦ ((H.length : ℝ≥0∞) + 2) * M.rolloutProb raw H))).trans_lt ?_
        simp_rw [add_mul]; rw [tsum_add, ENNReal.tsum_mul_left, M.tsum_rolloutProb raw, mul_one]
        exact ENNReal.add_lt_top.mpr ⟨M.tsum_length_mul_rolloutProb_lt_top raw, by norm_num⟩
    · by_cases hlast : raw.getLast? = some M.eot
      · have hc : verdictNextProb M V c₀ = PMF.pure (some (Sum.inr (V raw.dropLast))) := by
          rw [verdictNextProb_def, hparse]; simp [hnot, hlast]
        simp_rw [rawSeqProb_verdict_case2 M V hc]
        exact ⟨by rw [tsum_eq_single [Sum.inr (V raw.dropLast)]] <;> simp +contextual,
          by rw [tsum_eq_single [Sum.inr (V raw.dropLast)]] <;> simp +contextual⟩
      · apply hpure; rw [verdictNextProb_def, hparse]; simp [hnot, hlast]

/-- Autoregressive LLM on `VerdictToken Sigma` extending `M` with the deterministic verdict step
`V : List Sigma → Bool` (`\label{sec:canonical}`, lines 988–993). -/
noncomputable def verdictLLM {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) : AutoregressiveLLM (VerdictToken Sigma) :=
  mkAutoregressiveLLMOfRawSeqProb (verdictNextProb M V) (verdict_rawSeqProb_props M V)

/-- The verdict-augmented **LLM with thinking** (`\label{sec:canonical}`, lines 988–993) over
`VerdictToken Sigma`, with end-of-thinking token `Sum.inl M.eot`. -/
noncomputable def verdictThinkingLLM {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) : ThinkingLLM (VerdictToken Sigma) where
  model := verdictLLM M V
  eot := Sum.inl M.eot

theorem verdictThinkingLLM_model_nextProb {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) :
    (verdictThinkingLLM M V).model.nextProb = verdictNextProb M V :=
  mkAutoregressiveLLMOfRawSeqProb_nextProb _ _

theorem verdictThinkingLLM_eot {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool) :
    (verdictThinkingLLM M V).eot = Sum.inl M.eot := by rfl

/-- Deterministic verdict output stage (`prompt_value_final.tex`, lines 994–996):
`P_{M_V}(ACC | y H EOT)` equals `1` if `V(y ++ H) = true` and `0` otherwise. -/
theorem verdictThinkingLLM_outputStageProb_accToken {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool) (y H : List Sigma) :
    (verdictThinkingLLM M V).outputStageProb (y.map Sum.inl) (H.map Sum.inl) [accToken] =
      if V (y ++ H) = true then 1 else 0 := by
  rw [(verdictThinkingLLM M V).outputStageProb_def, (verdictThinkingLLM M V).outputContext_def,
    verdictThinkingLLM_eot, (verdictThinkingLLM M V).model.seqProb_cons,
    (verdictThinkingLLM M V).model.seqProb_nil, verdictThinkingLLM_model_nextProb,
    show y.map (Sum.inl : Sigma → VerdictToken Sigma) ++ H.map Sum.inl ++ [Sum.inl M.eot] =
      ((y ++ H) ++ [M.eot]).map Sum.inl by simp [List.append_assoc],
    verdictNextProb_append_eot M V (y ++ H), verdictNextProb_append_inr,
    PMF.pure_apply_self, mul_one]
  cases V (y ++ H) <;> simp [accToken]

/-- In any raw prompt context `y` with `M.eot ∉ y`, the rollout probability of `H.map Sum.inl` in
`verdictThinkingLLM M V` equals `M.rolloutProb y H` for every `H : List Sigma`. -/
theorem verdictThinkingLLM_rolloutProb_map_inl {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {y : List Sigma}
    (hy : M.eot ∉ y) (H : List Sigma) :
    (verdictThinkingLLM M V).rolloutProb (y.map Sum.inl) (H.map Sum.inl) = M.rolloutProb y H := by
  by_cases hH : M.eot ∈ H
  · rw [(verdictThinkingLLM M V).rolloutProb_eq_zero_of_mem_eot
      (verdictThinkingLLM_eot M V ▸ List.mem_map_of_mem hH), M.rolloutProb_eq_zero_of_mem_eot hH]
  · have hinl : (verdictThinkingLLM M V).eot ∉ H.map Sum.inl := by
      rw [verdictThinkingLLM_eot]; simpa using hH
    have hprod := rawPrefixProb_verdict_map_inl M V hy hH
    rw [rawPrefixProb_def, ← verdictThinkingLLM_model_nextProb M V] at hprod
    rw [(verdictThinkingLLM M V).rolloutProb_eq_prod_of_not_mem _ _ hinl,
      M.rolloutProb_eq_prod_of_not_mem y H hH, hprod, verdictThinkingLLM_model_nextProb,
      verdictThinkingLLM_eot, show y.map (Sum.inl : Sigma → VerdictToken Sigma) ++ H.map Sum.inl =
        (y ++ H).map Sum.inl by simp, verdictNextProb_map_inl M V (by simp [hy, hH]),
      pmf_map_option_inl_apply, pmf_map_option_inl_apply]

/-- Any thinking route `H'` containing a verdict token (`H' ∉ Set.range (List.map Sum.inl)`) has
rollout probability `0` under `verdictThinkingLLM M V` from `y.map Sum.inl` (`M.eot ∉ y`). -/
theorem verdictThinkingLLM_rolloutProb_eq_zero_of_not_mem_range {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {y : List Sigma}
    (hy : M.eot ∉ y) {H' : List (VerdictToken Sigma)}
    (hnot : H' ∉ Set.range (List.map (Sum.inl : Sigma → VerdictToken Sigma))) :
    (verdictThinkingLLM M V).rolloutProb (y.map Sum.inl) H' = 0 := by
  classical
  let f := (verdictThinkingLLM M V).rolloutProb (y.map Sum.inl)
  let R := Set.range (List.map (Sum.inl : Sigma → VerdictToken Sigma))
  have hle : (∑' x, R.indicator f x) + (∑' x, ({H'} : Set _).indicator f x) ≤ ∑' x, f x := by
    rw [← tsum_add]; refine tsum_le_tsum fun x ↦ ?_
    by_cases hxR : x ∈ R
    · simp [hxR, show x ≠ H' from fun heq ↦ hnot (heq ▸ hxR)]
    · by_cases hxH : x = H' <;> [subst hxH; simp [hxR, hxH]]; simp [R, hnot]
  have hR_sum : (∑' x, R.indicator f x) = 1 := by
    rw [← tsum_subtype R f,
      ← Equiv.tsum_eq (Equiv.ofInjective _ (List.map_injective_iff.mpr Sum.inl_injective))]
    change (∑' H : List Sigma, f (H.map Sum.inl)) = 1
    simp_rw [f, verdictThinkingLLM_rolloutProb_map_inl M V hy]; exact M.tsum_rolloutProb y
  rw [hR_sum, tsum_eq_single H' (by simp +contextual), Set.indicator_of_mem (Set.mem_singleton H'),
    (verdictThinkingLLM M V).tsum_rolloutProb (y.map Sum.inl)] at hle
  have h1 := congr_arg (· - 1) (le_antisymm hle le_self_add)
  simpa only [f, ENNReal.add_sub_cancel_left (by norm_num : (1 : ℝ≥0∞) ≠ ⊤), tsub_self] using h1

/-- Exact pushforward law for rollout distributions: for any raw context
`y` with `M.eot ∉ y`, `(verdictThinkingLLM M V).rolloutPMF (y.map Sum.inl)` is the pushforward of
`M.rolloutPMF y` along `List.map Sum.inl`. -/
theorem verdictThinkingLLM_rolloutPMF_map_inl {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool) {y : List Sigma}
    (hy : M.eot ∉ y) :
    (verdictThinkingLLM M V).rolloutPMF (y.map Sum.inl) =
      PMF.map (List.map Sum.inl) (M.rolloutPMF y) := by
  ext H'; rw [(verdictThinkingLLM M V).rolloutPMF_apply, PMF.map_apply]
  by_cases hmem : H' ∈ Set.range (List.map (Sum.inl : Sigma → VerdictToken Sigma))
  · obtain ⟨H, rfl⟩ := hmem
    rw [verdictThinkingLLM_rolloutProb_map_inl M V hy H, tsum_eq_single H]
    · simp
    · intro H₁ hne; simp [show H.map (Sum.inl : Sigma → VerdictToken Sigma) ≠ H₁.map Sum.inl from
        fun h ↦ hne ((List.map_injective_iff.mpr Sum.inl_injective) h).symm]
  · rw [verdictThinkingLLM_rolloutProb_eq_zero_of_not_mem_range M V hy hmem]; symm
    exact tsum_eq_zero_iff.mpr fun H ↦ by
      simp [show H' ≠ H.map Sum.inl from fun h ↦ hmem ⟨H, h.symm⟩]

/-- Acceptance cost `C_y(H) := min { κ(t) : t ∈ ℕ, V(y ++ H_{\le t}) = true }` (`min ∅ := ⊤`) of a
thinking route `H` under verifier `V` in context `y` (`prompt_value_final.tex`, lines 998–1002). -/
noncomputable def acceptanceCost {Sigma : Type*} (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y H : List Sigma) : ℝ≥0∞ :=
  ⨅ t : ℕ, if V (y ++ routePrefix H t) = true then κ.costENNReal (y.map Sum.inl) [accToken] t else ⊤

theorem acceptanceCost_def {Sigma : Type*} (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y H : List Sigma) :
    acceptanceCost V κ y H =
      ⨅ t : ℕ, if V (y ++ routePrefix H t) = true then
        κ.costENNReal (y.map Sum.inl) [accToken] t else ⊤ := by rfl

/-- Every acceptance cost satisfies `1 ≤ C_y(H)` since `1 ≤ κ(t)` and `1 ≤ ⊤`. -/
theorem one_le_acceptanceCost {Sigma : Type*} (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y H : List Sigma) : 1 ≤ acceptanceCost V κ y H :=
  acceptanceCost_def V κ y H ▸ le_iInf fun t ↦ by
    split_ifs <;> [exact κ.one_le_costENNReal _ _ t; exact le_top]

/-- Exact finite-truncation reduction for `acceptanceCost`: `C_y(H)` equals the finite minimum over
`t ∈ {0, …, |H|}`. -/
theorem acceptanceCost_eq_finset_inf_Iic {Sigma : Type*} (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y H : List Sigma) :
    acceptanceCost V κ y H =
      (Finset.Iic H.length).inf fun t ↦
        if V (y ++ routePrefix H t) = true then
          κ.costENNReal (y.map Sum.inl) [accToken] t else ⊤ := by
  rw [acceptanceCost_def, Finset.inf_eq_iInf]
  refine le_antisymm (le_iInf fun t ↦ le_iInf fun _ ↦ iInf_le _ t) (le_iInf fun t ↦ ?_)
  by_cases ht : t ≤ H.length
  · exact iInf₂_le t (Finset.mem_Iic.mpr ht)
  · have hge : H.length ≤ t := Nat.le_of_not_le ht
    refine (iInf₂_le H.length (Finset.mem_Iic.mpr le_rfl)).trans ?_
    rw [routePrefix_of_le le_rfl, routePrefix_of_le hge]
    split_ifs <;> [exact κ.costENNReal_mono _ _ hge; exact le_top]

/-- Realized-thought complexity of `ACC` equals `log₂ C_y(H)` (`prompt_value_final.tex`,
lines 1003–1004): `\widetilde{Kt}^\kappa_{M_V}(ACC | y; H) = log₂ C_y(H)`. -/
theorem verdict_aprioriKt_eq_log2_acceptanceCost {Sigma : Type*} [Fintype Sigma]
    [DecidableEq Sigma] (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) (y H : List Sigma) :
    (verdictThinkingLLM M V).aprioriKt κ (y.map Sum.inl) [accToken] (H.map Sum.inl) =
      log2ENNRealFun (acceptanceCost V κ y H) := by
  have hterm : ∀ t : ℕ,
      (verdictThinkingLLM M V).aprioriKtTerm κ (y.map Sum.inl) [accToken] (H.map Sum.inl) t =
        log2ENNRealFun (if V (y ++ routePrefix H t) = true then
          κ.costENNReal (y.map Sum.inl) [accToken] t else ⊤) := fun t ↦ by
    have hprob : (verdictThinkingLLM M V).model.seqProb
        ((verdictThinkingLLM M V).outputContext (y.map Sum.inl) (routePrefix (H.map Sum.inl) t))
        [accToken] = if V (y ++ routePrefix H t) = true then 1 else 0 := by
      rw [show routePrefix (H.map (Sum.inl : Sigma → VerdictToken Sigma)) t =
          (routePrefix H t).map Sum.inl by rw [routePrefix_def, routePrefix_def, List.map_take],
        ← (verdictThinkingLLM M V).outputStageProb_def]
      exact verdictThinkingLLM_outputStageProb_accToken M V y (routePrefix H t)
    rw [(verdictThinkingLLM M V).aprioriKtTerm_def, (verdictThinkingLLM M V).model.aprioriK_def,
      hprob]
    split_ifs <;> [rw [negLog2ENNReal_one, zero_add, κ.logCostENNReal_def];
      rw [negLog2ENNReal_zero, top_add, log2ENNRealFun_top]]
  rw [(verdictThinkingLLM M V).aprioriKt_def, acceptanceCost_def,
    log2ENNRealFun_iInf (fun t ↦ by split_ifs <;> [exact κ.one_le_costENNReal _ _ t; exact le_top])]
  exact iInf_congr hterm

/-- Probabilistic complexity of `ACC` in the verified setting (`prompt_value_final.tex`,
line 1007): for `δ > 0` and raw context `y` with `M.eot ∉ y`, writing
`τ_y = \med_\delta[C_y(H^y)]`, `\pKtt^\kappa_{M_V,\delta}(ACC | y) = log₂ τ_y`. -/
theorem verdict_pKtt_eq_log2_quantile {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) {δ : ℝ} (hδ0 : 0 < δ) {y : List Sigma}
    (hy : M.eot ∉ y) :
    (verdictThinkingLLM M V).pKtt κ δ (y.map Sum.inl) [accToken] =
      log2ENNRealFun (pmfLowerQuantile (M.rolloutPMF y) δ (acceptanceCost V κ y)) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  let _ : MeasurableSpace (List (VerdictToken Sigma)) := ⊤
  have hmap : pmfLowerQuantile (PMF.map (List.map Sum.inl) (M.rolloutPMF y)) δ
      ((verdictThinkingLLM M V).aprioriKt κ (y.map Sum.inl) [accToken]) =
      pmfLowerQuantile (M.rolloutPMF y) δ (fun H ↦ log2ENNRealFun (acceptanceCost V κ y H)) := by
    rw [pmfLowerQuantile_def, pmfLowerQuantile_def, measureLowerQuantile_def,
      measureLowerQuantile_def]
    congr 1; ext a; simp only [Set.mem_ofPred_eq]
    rw [PMF.toMeasure_map_apply _ _ {ω | _ ≤ a} Measurable.of_discrete MeasurableSet.of_discrete]
    simp only [Set.preimage_ofPred_eq, verdict_aprioriKt_eq_log2_acceptanceCost]
  rw [(verdictThinkingLLM M V).pKtt_def, verdictThinkingLLM_rolloutPMF_map_inl M V hy, hmap,
    ← log2ENNRealFun_pmfLowerQuantile (M.rolloutPMF y) hδ0 (one_le_acceptanceCost V κ y)]

/-- Thinking prompt value of `ACC` in the verified setting (`prompt_value_final.tex`,
lines 1009–1011): for `δ > 0` and raw prompt `p` (`M.eot ∉ p`), whenever the unprompted and
prompted acceptance-cost `δ`-quantiles `τ_ε` and `τ_p` are finite,
`\widetilde{Val}^\kappa_{M_V,\delta}(p; ACC) = log₂(τ_ε / τ_p)`. -/
theorem verdict_promptVal_eq_logb_ratio {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma]
    (M : ThinkingLLM Sigma) (V : List Sigma → Bool)
    (κ : TokenTimeFun (VerdictToken Sigma)) {δ : ℝ} (hδ0 : 0 < δ) {p : List Sigma}
    (hp_eot : M.eot ∉ p)
    (hτε : pmfLowerQuantile (M.rolloutPMF []) δ (acceptanceCost V κ []) ≠ ⊤)
    (hτp : pmfLowerQuantile (M.rolloutPMF p) δ (acceptanceCost V κ p) ≠ ⊤) :
    (verdictThinkingLLM M V).thinkingAprioriVal κ δ (p.map Sum.inl) [accToken] =
      Real.logb 2
        ((pmfLowerQuantile (M.rolloutPMF []) δ (acceptanceCost V κ [])).toReal /
          (pmfLowerQuantile (M.rolloutPMF p) δ (acceptanceCost V κ p)).toReal) := by
  set τε := pmfLowerQuantile (M.rolloutPMF []) δ (acceptanceCost V κ [])
  set τp := pmfLowerQuantile (M.rolloutPMF p) δ (acceptanceCost V κ p)
  have h1ε := one_le_pmfLowerQuantile_of_one_le (M.rolloutPMF []) hδ0 (one_le_acceptanceCost V κ [])
  have h1p := one_le_pmfLowerQuantile_of_one_le (M.rolloutPMF p) hδ0 (one_le_acceptanceCost V κ p)
  have hε_pos : 0 < τε.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le h1ε)) hτε
  have hp_pos : 0 < τp.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le h1p)) hτp
  have hε_eq : (verdictThinkingLLM M V).unpromptedPKtt κ δ [accToken] = log2ENNRealFun τε := by
    rw [(verdictThinkingLLM M V).unpromptedPKtt_apply]
    simpa using verdict_pKtt_eq_log2_quantile M V κ hδ0 (y := []) List.not_mem_nil
  rw [(verdictThinkingLLM M V).thinkingAprioriVal_def, hε_eq,
    verdict_pKtt_eq_log2_quantile M V κ hδ0 hp_eot, toReal_log2ENNRealFun_of_one_le h1ε hτε,
    toReal_log2ENNRealFun_of_one_le h1p hτp, Real.logb_div hε_pos.ne' hp_pos.ne']

end VerdictMachine

end Papers.arxiv_2608_16438
