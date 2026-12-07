module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12211.Benchmark

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Theorem 7: Source-First Reordering for Fixed Sources and Appendix G Boundaries

Formalizes fixed-source banks, history-dependent compliance, almost-sure-to-sure cap pruning,
source-first reordering (`thm:fixed`, Theorem 7), eq. (8) posterior value representations
(`fixed_value_eq`, `fixed_total_value_eq`), and Appendix G boundaries (`arXiv:2610.12211v1`).
-/

public section
noncomputable section
open scoped BigOperators
open Finset InformationTheory
namespace Papers.arxiv_2610_12211
universe u

section FixedBankAndProto

/-- History-dependent fixed source bank over world `Θ`, request labels `J`, and replies `Z`. -/
@[ext] structure FixedBank (Θ J Z : Type*) where
  /-- Source availability predicate given the prior source-only history `tr`. -/
  avail : List (J × Z) → J → Prop
  /-- Auxiliary reply kernel given the prior source-only history `tr` and request `j`. -/
  kernel : List (J × Z) → J → DiscreteChannel Θ Z

/-- Fixed-source interleaved protocol tagging each auxiliary `.call` with its request `req : J`. -/
inductive FixedProto (Θ Y J Z : Type*) : Type _ where
  /-- Terminate and output candidate `out`. -/
  | stop (out : Y) : FixedProto Θ Y J Z
  /-- Verify target candidate `y` and branch on reply `Bool`. -/
  | verify (y : Y) (next : Bool → FixedProto Θ Y J Z) : FixedProto Θ Y J Z
  /-- Make an auxiliary call for request `req` with channel `K`. -/
  | call (req : J) (K : DiscreteChannel Θ Z) (next : Z → FixedProto Θ Y J Z) : FixedProto Θ Y J Z
  /-- Draw private learner randomness from `μ`. -/
  | rand (μ : PMF Z) (next : Z → FixedProto Θ Y J Z) : FixedProto Θ Y J Z

namespace FixedProto
variable {Θ Y J Z : Type*}

/-- Forget request tags to view a `FixedProto` as an unlabelled `Proto`. -/
@[expose] def toProto : FixedProto Θ Y J Z → Proto Θ Y Z
  | .stop y => .stop y | .verify y f => .verify y fun a ↦ toProto (f a)
  | .call _ K f => .call K fun z ↦ toProto (f z) | .rand μ f => .rand μ fun z ↦ toProto (f z)

@[simp] lemma toProto_stop (y : Y) : (stop y : FixedProto Θ Y J Z).toProto = .stop y := by rfl
@[simp] lemma toProto_verify (y : Y) (f : Bool → FixedProto Θ Y J Z) :
    (verify y f).toProto = .verify y fun a ↦ (f a).toProto := by rfl
@[simp] lemma toProto_call (r : J) (K : DiscreteChannel Θ Z) (f : Z → FixedProto Θ Y J Z) :
    (call r K f).toProto = .call K fun z ↦ (f z).toProto := by rfl
@[simp] lemma toProto_rand (μ : PMF Z) (f : Z → FixedProto Θ Y J Z) :
    (rand μ f).toProto = .rand μ fun z ↦ (f z).toProto := by rfl

/-- Compliance of `FixedProto` with bank `B` from source history `tr` (ignoring target queries). -/
@[expose] def RespectsBank (B : FixedBank Θ J Z) : List (J × Z) → FixedProto Θ Y J Z → Prop
  | _, .stop _ => True
  | tr, .verify _ f => RespectsBank B tr (f true) ∧ RespectsBank B tr (f false)
  | tr, .call r K f =>
      B.avail tr r ∧ K = B.kernel tr r ∧ ∀ z, RespectsBank B (tr ++ [(r, z)]) (f z)
  | tr, .rand _ f => ∀ z, RespectsBank B tr (f z)

section
variable (B : FixedBank Θ J Z) (tr : List (J × Z))
@[simp] lemma respectsBank_stop (y : Y) : (stop y : FixedProto Θ Y J Z).RespectsBank B tr := trivial
@[simp] lemma respectsBank_verify (y : Y) (f : Bool → FixedProto Θ Y J Z) :
    (verify y f).RespectsBank B tr ↔ (f true).RespectsBank B tr ∧ (f false).RespectsBank B tr :=
  Iff.rfl
@[simp] lemma respectsBank_call (r : J) (K : DiscreteChannel Θ Z) (f : Z → FixedProto Θ Y J Z) :
    (call r K f).RespectsBank B tr ↔
      B.avail tr r ∧ K = B.kernel tr r ∧ ∀ z, (f z).RespectsBank B (tr ++ [(r, z)]) := Iff.rfl
@[simp] lemma respectsBank_rand (μ : PMF Z) (f : Z → FixedProto Θ Y J Z) :
    (rand μ f).RespectsBank B tr ↔ ∀ z, (f z).RespectsBank B tr := Iff.rfl
end

/-- Source-only predicate: a `FixedProto` makes no target `.verify` queries. -/
@[expose] def IsSourceOnly : FixedProto Θ Y J Z → Prop
  | .stop _ => True | .verify _ _ => False | .call _ _ f | .rand _ f => ∀ z, IsSourceOnly (f z)

@[simp] lemma isSourceOnly_stop (y : Y) : (stop y : FixedProto Θ Y J Z).IsSourceOnly := trivial
@[simp] lemma not_isSourceOnly_verify (y : Y) (f : Bool → FixedProto Θ Y J Z) :
    ¬ (verify y f).IsSourceOnly := id
@[simp] lemma isSourceOnly_call (r : J) (K : DiscreteChannel Θ Z) (f : Z → FixedProto Θ Y J Z) :
    (call r K f).IsSourceOnly ↔ ∀ z, (f z).IsSourceOnly := Iff.rfl
@[simp] lemma isSourceOnly_rand (μ : PMF Z) (f : Z → FixedProto Θ Y J Z) :
    (rand μ f).IsSourceOnly ↔ ∀ z, (f z).IsSourceOnly := Iff.rfl

/-- Restrict all auxiliary request labels appearing in a `FixedProto` to the subset `S`. -/
@[expose] def CallsSubset (S : Finset J) : FixedProto Θ Y J Z → Prop
  | .stop _ => True | .verify _ f => CallsSubset S (f true) ∧ CallsSubset S (f false)
  | .call r _ f => r ∈ S ∧ ∀ z, CallsSubset S (f z) | .rand _ f => ∀ z, CallsSubset S (f z)

end FixedProto
end FixedBankAndProto

section Helpers

private lemma le_sup_univ {α : Type*} [Fintype α] {a : ℕ} {g : α → ℕ} (z : α) (h : a ≤ g z) :
    a ≤ univ.sup g := h.trans (Finset.le_sup (mem_univ z))

private lemma mem_sup_le {α : Type*} [Fintype α] {c : ℕ} {g : α → ℕ} (z : α)
    (h : univ.sup g ≤ c) : g z ≤ c := (Finset.le_sup (mem_univ z)).trans h

private lemma proto_tdepth_eq_vdepth_of_isTargetOnly {Θ Y Z : Type*} [Fintype Z] :
    ∀ {t : Proto Θ Y Z}, t.IsTargetOnly → t.tdepth = t.vdepth
  | .stop _, _ => rfl
  | .verify _ _, h => by
      simp [proto_tdepth_eq_vdepth_of_isTargetOnly h.1, proto_tdepth_eq_vdepth_of_isTargetOnly h.2]
  | .call _ _, h => h.elim
  | .rand _ _, h => Finset.sup_congr rfl fun z _ ↦ proto_tdepth_eq_vdepth_of_isTargetOnly (h z)

private lemma proto_depths_le_tdepth {Θ Y Z : Type*} [Fintype Z] :
    ∀ u : Proto Θ Y Z, u.vdepth ≤ u.tdepth ∧ u.qdepth ≤ u.tdepth
  | .stop _ => ⟨le_rfl, le_rfl⟩
  | .verify _ f => by
      have hT := proto_depths_le_tdepth (f true); have hF := proto_depths_le_tdepth (f false)
      simp; constructor <;> omega
  | .call _ f => ⟨(Finset.sup_le fun z _ ↦ le_sup_univ z (proto_depths_le_tdepth (f z)).1).trans
      (Nat.le_add_left _ 1), Nat.add_le_add_left
        (Finset.sup_le fun z _ ↦ le_sup_univ z (proto_depths_le_tdepth (f z)).2) 1⟩
  | .rand _ f => ⟨Finset.sup_le fun z _ ↦ le_sup_univ z (proto_depths_le_tdepth (f z)).1,
      Finset.sup_le fun z _ ↦ le_sup_univ z (proto_depths_le_tdepth (f z)).2⟩

private lemma proto_ecalls_nonneg {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (θ : Θ), 0 ≤ t.ecalls f G θ
  | .stop _, _ => le_rfl
  | .verify _ g, θ =>
      sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g a) θ)
  | .call _ g, θ => add_nonneg zero_le_one
      (sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g z) θ))
  | .rand _ g, θ =>
      sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g z) θ)

private lemma proto_pAcc_le_one {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) : t.pAcc f G q ≤ 1 := by
  rw [Proto.pAcc_def]; exact q.sum_toReal_mul_le univ zero_le_one fun θ _ ↦ by
    rw [← Proto.succ_eq_acc_of_vdepth_le f G le_rfl θ]; exact Proto.succ_le_one f G t θ t.vdepth

private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1)
    {a : α} (ha : (μ a).toReal ≠ 0) : g a = 1 := by
  have hdiff : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hdiff a
    (mem_univ a))).resolve_left ha)).symm

private lemma pmf_sum_congr {α : Type*} [Fintype α] {μ : PMF α} {h g₁ g₂ : α → ℝ}
    (hh1 : ∀ a, h a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * h a = 1)
    (heq : ∀ a, h a = 1 → g₁ a = g₂ a) :
    ∑ a : α, (μ a).toReal * g₁ a = ∑ a : α, (μ a).toReal * g₂ a :=
  sum_congr rfl fun a _ ↦ by
    by_cases ha : (μ a).toReal = 0 <;> [simp [ha]; rw [heq a (pmf_sum_mul_eq_one_imp hh1 hsum ha)]]

private lemma branch_halt_eq_one {Θ α : Type*} [Fintype α] {θ : Θ} {w : Θ → ℝ}
    (hw : ∀ θ', 0 ≤ w θ') {μ : Θ → PMF α} {h : α → Θ → ℝ} (hh1 : ∀ a, h a θ ≤ 1)
    (hhalt : ∀ θ', 0 < w θ' → ∑ a : α, (μ θ' a).toReal * h a θ' = 1)
    {a : α} (hpos : 0 < w θ * (μ θ a).toReal) : h a θ = 1 :=
  pmf_sum_mul_eq_one_imp hh1 (hhalt θ (lt_of_le_of_ne (hw θ) fun h0 ↦ absurd hpos (by simp [← h0])))
    fun h0 ↦ absurd hpos (by simp [h0])

private lemma baux_eq_zero_of_zero {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) {w : Θ → ℝ}, (∀ θ, w θ = 0) → t.baux f G w = 0
  | .stop _, _, _ => rfl
  | .verify _ g, _, hw =>
      sum_eq_zero fun a _ ↦ baux_eq_zero_of_zero f G (g a) fun θ ↦ by rw [hw θ, zero_mul]
  | .call _ g, _, hw => by
      simp only [Proto.baux_call, charge_def, hw, zero_mul, sum_const_zero, zero_add]
      exact sum_eq_zero fun z _ ↦ baux_eq_zero_of_zero f G (g z) fun _ ↦ rfl
  | .rand _ g, _, hw =>
      sum_eq_zero fun z _ ↦ baux_eq_zero_of_zero f G (g z) fun θ ↦ by rw [hw θ, zero_mul]

end Helpers

section CapPruning

/-- Step function decrementing verification budget `n`. -/
def capStepV : ℕ × ℕ → Option (ℕ × ℕ) | (_, 0) => none | (b, n + 1) => some (b, n)
/-- Step function decrementing auxiliary call budget `b`. -/
def capStepQ : ℕ × ℕ → Option (ℕ × ℕ) | (0, _) => none | (b + 1, n) => some (b, n)
/-- Step function decrementing total budget `C`. -/
def totStep : ℕ → Option ℕ | 0 => none | C + 1 => some C

/-- Generic probability of halting within budgets stepped by `sV` and `sQ`. -/
def haltWith {Θ Y Z α : Type*} [Fintype Z] (sV sQ : α → Option α)
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → Θ → α → ℝ
  | .stop _, _, _ => 1
  | .verify y g, θ, s => match sV s with
      | none => 0 | some s' => ∑ a : Bool, (G (f θ y) a).toReal * haltWith sV sQ f G (g a) θ s'
  | .call K g, θ, s => match sQ s with
      | none => 0 | some s' => ∑ z : Z, (K θ z).toReal * haltWith sV sQ f G (g z) θ s'
  | .rand μ g, θ, s => ∑ z : Z, (μ z).toReal * haltWith sV sQ f G (g z) θ s

private lemma haltWith_le_one {Θ Y Z α : Type*} [Fintype Z] (sV sQ : α → Option α)
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (s : α), haltWith sV sQ f G t θ s ≤ 1
  | .stop _, _, _ => le_rfl
  | .verify y g, θ, s => by
      simp only [haltWith]; split
      · exact zero_le_one
      · exact (G (f θ y)).sum_toReal_mul_le univ zero_le_one fun a _ ↦
          haltWith_le_one sV sQ f G (g a) θ _
  | .call K g, θ, s => by
      simp only [haltWith]; split
      · exact zero_le_one
      · exact (K θ).sum_toReal_mul_le univ zero_le_one fun z _ ↦
          haltWith_le_one sV sQ f G (g z) θ _
  | .rand μ g, θ, s =>
      μ.sum_toReal_mul_le univ zero_le_one fun z _ ↦ haltWith_le_one sV sQ f G (g z) θ s

/-- Generic branch pruning with fallback candidate `d` using budget steps `sV` and `sQ`. -/
def pruneWith {Θ Y J Z α : Type*} (sV sQ : α → Option α) (d : Y) :
    FixedProto Θ Y J Z → α → FixedProto Θ Y J Z
  | .stop y, _ => .stop y
  | .verify y g, s =>
      match sV s with | none => .stop d | some s' => .verify y fun a ↦ pruneWith sV sQ d (g a) s'
  | .call r K g, s =>
      match sQ s with | none => .stop d | some s' => .call r K fun z ↦ pruneWith sV sQ d (g z) s'
  | .rand μ g, s => .rand μ fun z ↦ pruneWith sV sQ d (g z) s

private lemma pruneWith_respectsBank {Θ Y J Z α : Type*} (sV sQ : α → Option α) (d : Y)
    (B : FixedBank Θ J Z) : ∀ {t : FixedProto Θ Y J Z} {tr : List (J × Z)} (s : α),
      t.RespectsBank B tr → (pruneWith sV sQ d t s).RespectsBank B tr
  | .stop _, _, _, _ => trivial
  | .verify _ g, _, s, ht => by
      simp only [pruneWith]; split
      · trivial
      · exact ⟨pruneWith_respectsBank sV sQ d B _ ht.1, pruneWith_respectsBank sV sQ d B _ ht.2⟩
  | .call _ _ g, _, s, ht => by
      simp only [pruneWith]; split
      · trivial
      · exact ⟨ht.1, ht.2.1, fun z ↦ pruneWith_respectsBank sV sQ d B _ (ht.2.2 z)⟩
  | .rand _ g, _, s, ht => fun z ↦ pruneWith_respectsBank sV sQ d B s (ht z)

private lemma pruneWith_eq_of_haltWith {Θ Y J Z α : Type*} [Fintype Z] (sV sQ : α → Option α)
    (d : Y) (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : FixedProto Θ Y J Z) (θ : Θ) (s : α), haltWith sV sQ f G t.toProto θ s = 1 →
      (pruneWith sV sQ d t s).toProto.acc f G θ = t.toProto.acc f G θ ∧
        (pruneWith sV sQ d t s).toProto.ecalls f G θ = t.toProto.ecalls f G θ
  | .stop _, _, _, _ => ⟨rfl, rfl⟩
  | .verify _ g, θ, s, hh => by
      simp only [FixedProto.toProto_verify, haltWith] at hh; simp only [pruneWith]
      cases hs : sV s with | none => simp [hs] at hh | some s' =>
        simp only [hs] at hh; have ih := fun a h ↦ pruneWith_eq_of_haltWith sV sQ d f G (g a) θ s' h
        exact ⟨pmf_sum_congr (fun _ ↦ haltWith_le_one sV sQ f G _ θ s') hh fun a h ↦ (ih a h).1,
          pmf_sum_congr (fun _ ↦ haltWith_le_one sV sQ f G _ θ s') hh fun a h ↦ (ih a h).2⟩
  | .call _ _ g, θ, s, hh => by
      simp only [FixedProto.toProto_call, haltWith] at hh; simp only [pruneWith]
      cases hs : sQ s with | none => simp [hs] at hh | some s' =>
        simp only [hs] at hh; have ih := fun z h ↦ pruneWith_eq_of_haltWith sV sQ d f G (g z) θ s' h
        exact ⟨pmf_sum_congr (fun _ ↦ haltWith_le_one sV sQ f G _ θ s') hh fun z h ↦ (ih z h).1,
          congrArg (1 + ·)
            (pmf_sum_congr (fun _ ↦ haltWith_le_one sV sQ f G _ θ s') hh fun z h ↦ (ih z h).2)⟩
  | .rand _ g, θ, s, hh =>
      have ih := fun z h ↦ pruneWith_eq_of_haltWith sV sQ d f G (g z) θ s h
      ⟨pmf_sum_congr (fun _ ↦ haltWith_le_one sV sQ f G _ θ s) hh fun z h ↦ (ih z h).1,
        pmf_sum_congr (fun _ ↦ haltWith_le_one sV sQ f G _ θ s) hh fun z h ↦ (ih z h).2⟩

private lemma baux_none_eq {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ)
    (h0 : ∀ θ, 0 < w θ → (0 : ℝ) = 1) : (0 : ℝ) = t.baux f G w :=
  (baux_eq_zero_of_zero f G t fun θ ↦
    (eq_or_lt_of_le (hw θ)).elim Eq.symm fun hp ↦ absurd (h0 θ hp) zero_ne_one).symm

private lemma baux_pruneWith_eq {Θ Y J Z α : Type*} [Fintype Θ] [Fintype Z]
    (sV sQ : α → Option α) (d : Y) (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : FixedProto Θ Y J Z) (s : α) (w : Θ → ℝ), (∀ θ, 0 ≤ w θ) →
      (∀ θ, 0 < w θ → haltWith sV sQ f G t.toProto θ s = 1) →
      (pruneWith sV sQ d t s).toProto.baux f G w = t.toProto.baux f G w
  | .stop _, _, _, _, _ => rfl
  | .verify _ g, s, w, hw, hh => by
      simp only [pruneWith]
      cases hs : sV s with
      | none =>
          exact baux_none_eq f G _ hw fun θ hp ↦ by
            have h := hh θ hp; simp only [FixedProto.toProto_verify, haltWith, hs] at h; exact h
      | some s' =>
          simp only [FixedProto.toProto_verify, Proto.baux_verify]
          exact sum_congr rfl fun a _ ↦ baux_pruneWith_eq sV sQ d f G (g a) s' _
            (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg) fun θ hp ↦ branch_halt_eq_one hw
              (fun _ ↦ haltWith_le_one sV sQ f G _ θ s') (fun θ' hθ' ↦ by
                have h := hh θ' hθ'; simp only [FixedProto.toProto_verify, haltWith, hs] at h
                exact h) hp
  | .call _ _ g, s, w, hw, hh => by
      simp only [pruneWith]
      cases hs : sQ s with
      | none =>
          exact baux_none_eq f G _ hw fun θ hp ↦ by
            have h := hh θ hp; simp only [FixedProto.toProto_call, haltWith, hs] at h; exact h
      | some s' =>
          simp only [FixedProto.toProto_call, Proto.baux_call]
          exact congrArg (_ + ·) (sum_congr rfl fun z _ ↦ baux_pruneWith_eq sV sQ d f G (g z) s' _
            (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg) fun θ hp ↦ branch_halt_eq_one hw
              (fun _ ↦ haltWith_le_one sV sQ f G _ θ s') (fun θ' hθ' ↦ by
                have h := hh θ' hθ'; simp only [FixedProto.toProto_call, haltWith, hs] at h
                exact h) hp)
  | .rand _ g, s, w, hw, hh => sum_congr rfl fun z _ ↦
      baux_pruneWith_eq sV sQ d f G (g z) s _ (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
        fun θ hp ↦ branch_halt_eq_one hw (fun _ ↦ haltWith_le_one sV sQ f G _ θ s) hh hp

private lemma as_to_sure_with {Θ Y J Z α : Type*} [Fintype Θ] [Fintype Z] (sV sQ : α → Option α)
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (B : FixedBank Θ J Z)
    (tr : List (J × Z)) (q : PMF Θ) (t : FixedProto Θ Y J Z) (d : Y) (s : α) (k : ℕ)
    (hv : (pruneWith sV sQ d t s).toProto.vdepth ≤ k) (ht : t.RespectsBank B tr)
    (has : ∀ θ ∈ q.support, haltWith sV sQ f G t.toProto θ s = 1) :
    let t' := pruneWith sV sQ d t s
    t'.RespectsBank B tr ∧ t'.toProto.pSucc f G q k = t.toProto.pAcc f G q ∧
      t'.toProto.pAcc f G q = t.toProto.pAcc f G q ∧
      t'.toProto.pEcalls f G q = t.toProto.pEcalls f G q ∧
      t'.toProto.baux f G (fun θ ↦ (q θ).toReal) = t.toProto.baux f G (fun θ ↦ (q θ).toReal) := by
  have hsum : ∀ g₁ g₂ : Θ → ℝ, (∀ θ ∈ q.support, g₁ θ = g₂ θ) →
      ∑ θ : Θ, (q θ).toReal * g₁ θ = ∑ θ : Θ, (q θ).toReal * g₂ θ := fun g₁ g₂ h ↦
    sum_congr rfl fun θ _ ↦ by
      by_cases hq : θ ∈ q.support <;> [rw [h θ hq]; simp [(q.apply_eq_zero_iff θ).mpr hq]]
  have hacc : (pruneWith sV sQ d t s).toProto.pAcc f G q = t.toProto.pAcc f G q := by
    simp only [Proto.pAcc_def]
    exact hsum _ _ fun θ hq ↦ (pruneWith_eq_of_haltWith sV sQ d f G t θ s (has θ hq)).1
  refine ⟨pruneWith_respectsBank sV sQ d B s ht, ?_, hacc, ?_, ?_⟩
  · rw [← hacc, Proto.pSucc_def, Proto.pAcc_def]
    exact sum_congr rfl fun θ _ ↦ congrArg ((q θ).toReal * ·)
      (Proto.succ_eq_acc_of_vdepth_le f G hv θ)
  · simp only [Proto.pEcalls_def]
    exact hsum _ _ fun θ hq ↦ (pruneWith_eq_of_haltWith sV sQ d f G t θ s (has θ hq)).2
  · refine baux_pruneWith_eq sV sQ d f G t s _ (fun _ ↦ ENNReal.toReal_nonneg) fun θ hp ↦ has θ ?_
    rw [PMF.mem_support_iff]; exact fun h0 ↦ absurd hp (by simp [h0])

/-- Joint cap-halting probability $\mathbb{P}(Q \le b, N \le n \mid \Theta = \theta)$. -/
def Proto.haltCaps {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (t : Proto Θ Y Z) (θ : Θ) (b n : ℕ) : ℝ := haltWith capStepV capStepQ f G t θ (b, n)

/-- Total-cap halting probability $\mathbb{P}(Q + N \le C \mid \Theta = \theta)$. -/
def Proto.haltTotal {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (t : Proto Θ Y Z) (θ : Θ) (C : ℕ) : ℝ := haltWith totStep totStep f G t θ C

namespace FixedProto
variable {Θ Y J Z : Type*}

/-- Prune branches to enforce pathwise caps `qdepth ≤ b` and `vdepth ≤ n`. -/
def pruneCaps (d : Y) (t : FixedProto Θ Y J Z) (b n : ℕ) : FixedProto Θ Y J Z :=
  pruneWith capStepV capStepQ d t (b, n)

/-- Prune branches to enforce pathwise total cap `tdepth ≤ C`. -/
def pruneTotal (d : Y) (t : FixedProto Θ Y J Z) (C : ℕ) : FixedProto Θ Y J Z :=
  pruneWith totStep totStep d t C

private lemma pruneCaps_depths_le [Fintype Z] (d : Y) : ∀ (t : FixedProto Θ Y J Z) (b n : ℕ),
    (t.pruneCaps d b n).toProto.qdepth ≤ b ∧ (t.pruneCaps d b n).toProto.vdepth ≤ n
  | .stop _, _, _ | .verify _ _, _, 0 | .call _ _ _, 0, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | .verify _ g, b, n + 1 => by
      have hT := pruneCaps_depths_le d (g true) b n; have hF := pruneCaps_depths_le d (g false) b n
      simp only [pruneCaps, pruneWith, capStepV, toProto_verify, Proto.qdepth_verify,
        Proto.vdepth_verify] at hT hF ⊢; exact ⟨max_le hT.1 hF.1, by omega⟩
  | .call _ _ g, b + 1, n => by
      have ih := fun z ↦ pruneCaps_depths_le d (g z) b n
      simp only [pruneCaps, pruneWith, capStepQ, toProto_call, Proto.qdepth_call,
        Proto.vdepth_call] at ih ⊢
      exact ⟨(Nat.add_le_add_left (Finset.sup_le fun z _ ↦ (ih z).1) 1).trans_eq
        (Nat.add_comm 1 b), Finset.sup_le fun z _ ↦ (ih z).2⟩
  | .rand _ g, b, n => by
      have ih := fun z ↦ pruneCaps_depths_le d (g z) b n
      simp only [pruneCaps, pruneWith, toProto_rand, Proto.qdepth_rand, Proto.vdepth_rand] at ih ⊢
      exact ⟨Finset.sup_le fun z _ ↦ (ih z).1, Finset.sup_le fun z _ ↦ (ih z).2⟩

private lemma pruneTotal_tdepth_le [Fintype Z] (d : Y) :
    ∀ (t : FixedProto Θ Y J Z) (C : ℕ), (t.pruneTotal d C).toProto.tdepth ≤ C
  | .stop _, _ | .verify _ _, 0 | .call _ _ _, 0 => Nat.zero_le _
  | .verify _ g, C + 1 => by
      have hT := pruneTotal_tdepth_le d (g true) C; have hF := pruneTotal_tdepth_le d (g false) C
      simp only [pruneTotal, pruneWith, totStep, toProto_verify, Proto.tdepth_verify] at hT hF ⊢
      omega
  | .call _ _ g, C + 1 => by
      have ih := fun z ↦ pruneTotal_tdepth_le d (g z) C
      simp only [pruneTotal, pruneWith, totStep, toProto_call, Proto.tdepth_call] at ih ⊢
      have hs := Finset.sup_le fun z (_ : z ∈ univ) ↦ ih z; omega
  | .rand _ g, C => by
      have ih := fun z ↦ pruneTotal_tdepth_le d (g z) C
      simp only [pruneTotal, pruneWith, toProto_rand, Proto.tdepth_rand] at ih ⊢
      exact Finset.sup_le fun z _ ↦ ih z

/-- **Almost-sure to pathwise cap pruning (`Q ≤ b`, `N ≤ n`)** for `FixedProto`. -/
theorem as_to_sure_fixed [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (B : FixedBank Θ J Z) (tr : List (J × Z)) (q : PMF Θ)
    (t : FixedProto Θ Y J Z) (d : Y) (b n : ℕ) (ht : t.RespectsBank B tr)
    (has : ∀ θ ∈ q.support, t.toProto.haltCaps f G θ b n = 1) :
    let t' := t.pruneCaps d b n
    t'.RespectsBank B tr ∧ t'.toProto.qdepth ≤ b ∧ t'.toProto.vdepth ≤ n ∧
      t'.toProto.pSucc f G q n = t.toProto.pAcc f G q ∧
      t'.toProto.pAcc f G q = t.toProto.pAcc f G q ∧
      t'.toProto.pEcalls f G q = t.toProto.pEcalls f G q ∧
      t'.toProto.baux f G (fun θ ↦ (q θ).toReal) = t.toProto.baux f G (fun θ ↦ (q θ).toReal) :=
  have hd := pruneCaps_depths_le d t b n
  have h := as_to_sure_with capStepV capStepQ f G B tr q t d (b, n) n hd.2 ht has
  ⟨h.1, hd.1, hd.2, h.2⟩

/-- **Almost-sure to pathwise total-cap pruning (`Q + N ≤ C`)** for `FixedProto`. -/
theorem as_to_sure_fixed_total [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (B : FixedBank Θ J Z) (tr : List (J × Z)) (q : PMF Θ)
    (t : FixedProto Θ Y J Z) (d : Y) (C : ℕ) (ht : t.RespectsBank B tr)
    (has : ∀ θ ∈ q.support, t.toProto.haltTotal f G θ C = 1) :
    let t' := t.pruneTotal d C
    t'.RespectsBank B tr ∧ t'.toProto.tdepth ≤ C ∧ t'.toProto.pSucc f G q C = t.toProto.pAcc f G q ∧
      t'.toProto.pAcc f G q = t.toProto.pAcc f G q ∧
      t'.toProto.pEcalls f G q = t.toProto.pEcalls f G q ∧
      t'.toProto.baux f G (fun θ ↦ (q θ).toReal) = t.toProto.baux f G (fun θ ↦ (q θ).toReal) :=
  have h := as_to_sure_with totStep totStep f G B tr q t d C C
    ((proto_depths_le_tdepth _).1.trans (pruneTotal_tdepth_le d t C)) ht has
  ⟨h.1, pruneTotal_tdepth_le d t C, h.2⟩

end FixedProto
end CapPruning

section ReorderingAndThm7
variable {Θ Y J Z : Type*}

/-- Verify candidates of `L` in order, stopping on acceptance and falling back to `tail`. -/
def appendListVerify : List Y → FixedProto Θ Y J Z → FixedProto Θ Y J Z
  | [], tail => tail
  | y :: rest, tail => .verify y fun a ↦ if a then .stop y else appendListVerify rest tail

lemma appendListVerify_respectsBank (B : FixedBank Θ J Z) (tr : List (J × Z))
    (tail : FixedProto Θ Y J Z) (ht : tail.RespectsBank B tr) :
    ∀ L : List Y, (appendListVerify L tail).RespectsBank B tr
  | [] => ht | _ :: rest => ⟨trivial, appendListVerify_respectsBank B tr tail ht rest⟩

lemma appendListVerify_isTargetOnly (tail : FixedProto Θ Y J Z) (ht : tail.toProto.IsTargetOnly) :
    ∀ L : List Y, (appendListVerify L tail).toProto.IsTargetOnly
  | [] => ht | _ :: rest => ⟨trivial, appendListVerify_isTargetOnly tail ht rest⟩

@[simp] lemma appendListVerify_vdepth [Fintype Z] (tail : FixedProto Θ Y J Z) :
    ∀ L : List Y, (appendListVerify L tail).toProto.vdepth = L.length + tail.toProto.vdepth
  | [] => by simp [appendListVerify]
  | _ :: rest => by simp [appendListVerify, appendListVerify_vdepth tail rest]; omega

@[simp] lemma appendListVerify_qdepth [Fintype Z] (tail : FixedProto Θ Y J Z) :
    ∀ L : List Y, (appendListVerify L tail).toProto.qdepth = tail.toProto.qdepth
  | [] => rfl | _ :: rest => by simp [appendListVerify, appendListVerify_qdepth tail rest]

@[simp] lemma appendListVerify_tdepth [Fintype Z] (tail : FixedProto Θ Y J Z) :
    ∀ L : List Y, (appendListVerify L tail).toProto.tdepth = L.length + tail.toProto.tdepth
  | [] => by simp [appendListVerify]
  | _ :: rest => by simp [appendListVerify, appendListVerify_tdepth tail rest]; omega

lemma appendListVerify_acc [Fintype Z] (f : Θ → Y → Bool) (tail : FixedProto Θ Y J Z) (θ : Θ) :
    ∀ L : List Y, (appendListVerify L tail).toProto.acc f exactVerifier θ =
      if ∃ y ∈ L, f θ y = true then 1 else tail.toProto.acc f exactVerifier θ
  | [] => by simp [appendListVerify]
  | y :: rest => by
      simp only [appendListVerify, FixedProto.toProto_verify, Proto.acc_verify, Fintype.sum_bool]
      by_cases hfy : f θ y = true
      · simp [hfy]
      · simp only [Bool.eq_false_iff.mpr hfy, exactVerifier_apply, Bool.false_eq_true, ite_true,
          ite_false, zero_mul, one_mul, zero_add, List.mem_cons, exists_eq_or_imp, false_or]
        exact appendListVerify_acc f tail θ rest

namespace FixedProto

/-- Reorder `t` to source-first form by walking the virtual all-`false` verification path. -/
def reorderAux (pending : List Y) : FixedProto Θ Y J Z → FixedProto Θ Y J Z
  | .stop out => appendListVerify pending (.stop out)
  | .verify y g => reorderAux (pending ++ [y]) (g false)
  | .call r K g => .call r K fun z ↦ reorderAux pending (g z)
  | .rand μ g => .rand μ fun z ↦ reorderAux pending (g z)

/-- Source-first replacement of a fixed-source protocol (`reorderAux []`). -/
def reorder (t : FixedProto Θ Y J Z) : FixedProto Θ Y J Z := t.reorderAux []

private lemma reorderAux_respectsBank (B : FixedBank Θ J Z) :
    ∀ {t : FixedProto Θ Y J Z} {tr : List (J × Z)} (p : List Y),
      t.RespectsBank B tr → (t.reorderAux p).RespectsBank B tr
  | .stop out, tr, p, _ => appendListVerify_respectsBank B tr (.stop out) trivial p
  | .verify _ _, _, p, ht => reorderAux_respectsBank B (p ++ [_]) ht.2
  | .call _ _ _, _, p, ⟨ha, hk, hn⟩ => ⟨ha, hk, fun z ↦ reorderAux_respectsBank B p (hn z)⟩
  | .rand _ _, _, p, ht => fun z ↦ reorderAux_respectsBank B p (ht z)

/-- Source-first reordering preserves bank compliance. -/
theorem reorder_respectsBank (B : FixedBank Θ J Z) {t : FixedProto Θ Y J Z} {tr : List (J × Z)}
    (ht : t.RespectsBank B tr) : t.reorder.RespectsBank B tr := reorderAux_respectsBank B [] ht

private lemma isTargetOnly_isSourceFirst : ∀ {t : Proto Θ Y Z}, t.IsTargetOnly → t.IsSourceFirst
  | .stop _, _ => trivial
  | .verify y g, ht =>
      (Proto.isSourceFirst_verify y g).mpr ((Proto.isTargetOnly_verify y g).mp ht)
  | .call _ _, ht => ht.elim | .rand _ _, ht => fun z ↦ isTargetOnly_isSourceFirst (ht z)

private lemma reorderAux_isSourceFirst :
    ∀ (t : FixedProto Θ Y J Z) (p : List Y), (t.reorderAux p).toProto.IsSourceFirst
  | .stop out, p =>
      isTargetOnly_isSourceFirst (appendListVerify_isTargetOnly (.stop out) trivial p)
  | .verify y g, p => reorderAux_isSourceFirst (g false) (p ++ [y])
  | .call _ _ g, p | .rand _ g, p => fun z ↦ reorderAux_isSourceFirst (g z) p

/-- `t.reorder` is source-first (`IsSourceFirst`). -/
theorem reorder_isSourceFirst (t : FixedProto Θ Y J Z) : t.reorder.toProto.IsSourceFirst :=
  reorderAux_isSourceFirst t []

private lemma reorderAux_depths_le [Fintype Z] :
    ∀ (t : FixedProto Θ Y J Z) (p : List Y),
      (t.reorderAux p).toProto.vdepth ≤ p.length + t.toProto.vdepth ∧
      (t.reorderAux p).toProto.qdepth ≤ t.toProto.qdepth ∧
      (t.reorderAux p).toProto.tdepth ≤ p.length + t.toProto.tdepth
  | .stop _, p => by simp [reorderAux]
  | .verify y g, p => by
      have ih := reorderAux_depths_le (g false) (p ++ [y])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [reorderAux, toProto_verify, Proto.vdepth_verify, Proto.qdepth_verify,
        Proto.tdepth_verify]; exact ⟨by omega, ih.2.1.trans (le_max_right _ _), by omega⟩
  | .call _ _ g, p => by
      have ih := fun z ↦ reorderAux_depths_le (g z) p
      simp only [reorderAux, toProto_call, Proto.vdepth_call, Proto.qdepth_call, Proto.tdepth_call]
      refine ⟨Finset.sup_le fun z _ ↦ (ih z).1.trans (Nat.add_le_add_left
        (Finset.le_sup (f := fun z ↦ (g z).toProto.vdepth) (mem_univ z)) p.length),
        Nat.add_le_add_left (Finset.sup_le fun z _ ↦ le_sup_univ z (ih z).2.1) 1, ?_⟩
      have ht := Finset.sup_le fun z (_ : z ∈ univ) ↦ (ih z).2.2.trans (Nat.add_le_add_left
        (Finset.le_sup (f := fun z ↦ (g z).toProto.tdepth) (mem_univ z)) p.length)
      omega
  | .rand _ g, p =>
      have ih := fun z ↦ reorderAux_depths_le (g z) p
      ⟨Finset.sup_le fun z _ ↦ (ih z).1.trans (Nat.add_le_add_left
        (Finset.le_sup (f := fun z ↦ (g z).toProto.vdepth) (mem_univ z)) p.length),
       Finset.sup_le fun z _ ↦ le_sup_univ z (ih z).2.1,
       Finset.sup_le fun z _ ↦ (ih z).2.2.trans (Nat.add_le_add_left
        (Finset.le_sup (f := fun z ↦ (g z).toProto.tdepth) (mem_univ z)) p.length)⟩

/-- `t.reorder` does not increase verification depth. -/
theorem reorder_vdepth_le [Fintype Z] (t : FixedProto Θ Y J Z) :
    t.reorder.toProto.vdepth ≤ t.toProto.vdepth := by
  have h := (reorderAux_depths_le t []).1; simp only [List.length_nil, Nat.zero_add] at h; exact h

/-- `t.reorder` does not increase auxiliary call depth. -/
theorem reorder_qdepth_le [Fintype Z] (t : FixedProto Θ Y J Z) :
    t.reorder.toProto.qdepth ≤ t.toProto.qdepth := (reorderAux_depths_le t []).2.1

/-- `t.reorder` does not increase total call depth `Q + N`. -/
theorem reorder_tdepth_le [Fintype Z] (t : FixedProto Θ Y J Z) :
    t.reorder.toProto.tdepth ≤ t.toProto.tdepth := by
  have h := (reorderAux_depths_le t []).2.2; simp only [List.length_nil, Nat.zero_add] at h; exact h

private lemma reorderAux_acc [Fintype Z] (f : Θ → Y → Bool) :
    ∀ (t : FixedProto Θ Y J Z) (p : List Y) (θ : Θ),
      ((∃ y ∈ p, f θ y = true) → (t.reorderAux p).toProto.acc f exactVerifier θ = 1) ∧
        t.toProto.acc f exactVerifier θ ≤ (t.reorderAux p).toProto.acc f exactVerifier θ
  | .stop out, p, θ => by
      simp only [reorderAux, appendListVerify_acc, toProto_stop, Proto.acc_stop]
      exact ⟨fun h ↦ by simp [h], by split_ifs <;> norm_num⟩
  | .verify y g, p, θ => by
      have ih := reorderAux_acc f (g false) (p ++ [y]) θ
      refine ⟨fun ⟨y', hy', hfy'⟩ ↦ ih.1 ⟨y', List.mem_append_left _ hy', hfy'⟩, ?_⟩
      simp only [reorderAux, toProto_verify, Proto.acc_verify, Fintype.sum_bool]
      by_cases hfy : f θ y = true
      · simp only [hfy, exactVerifier_apply, ite_true, ite_false, Bool.true_eq_false, one_mul,
          zero_mul, add_zero, ih.1 ⟨y, List.mem_append_right _ (by simp), hfy⟩]
        rw [← Proto.succ_eq_acc_of_vdepth_le f exactVerifier le_rfl θ]
        exact Proto.succ_le_one f exactVerifier (g true).toProto θ _
      · simp only [Bool.eq_false_iff.mpr hfy, exactVerifier_apply, Bool.false_eq_true, ite_true,
          ite_false, zero_mul, one_mul, zero_add]; exact ih.2
  | .call _ _ g, p, θ => by
      simp only [reorderAux, toProto_call, Proto.acc_call]
      exact ⟨fun hm ↦ by simp [fun z ↦ (reorderAux_acc f (g z) p θ).1 hm],
        sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (reorderAux_acc f (g z) p θ).2 ENNReal.toReal_nonneg⟩
  | .rand _ g, p, θ => by
      simp only [reorderAux, toProto_rand, Proto.acc_rand]
      exact ⟨fun hm ↦ by simp [fun z ↦ (reorderAux_acc f (g z) p θ).1 hm],
        sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (reorderAux_acc f (g z) p θ).2 ENNReal.toReal_nonneg⟩

/-- World-by-world exact-verification domination under source-first reordering. -/
theorem reorder_acc_le [Fintype Z] (f : Θ → Y → Bool) (t : FixedProto Θ Y J Z) (θ : Θ) :
    t.toProto.acc f exactVerifier θ ≤ t.reorder.toProto.acc f exactVerifier θ :=
  (reorderAux_acc f t [] θ).2

end FixedProto

section Thm7Statements
variable [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool) (B : FixedBank Θ J Z) (tr : List (J × Z))
  (q : PMF Θ)

private lemma pAcc_le_of_acc_le {t₁ t₂ : Proto Θ Y Z}
    (h : ∀ θ, t₁.acc f exactVerifier θ ≤ t₂.acc f exactVerifier θ) :
    t₁.pAcc f exactVerifier q ≤ t₂.pAcc f exactVerifier q := by
  simp only [Proto.pAcc_def]
  exact sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (h θ) ENNReal.toReal_nonneg

/-- **Theorem 7 (`thm:fixed`, rectangular caps `Q ≤ b`, `N ≤ n`)**: source-first replacement
preserves bank compliance and caps while dominating world-by-world and prior-averaged accuracy. -/
theorem thm7_fixed_caps {t : FixedProto Θ Y J Z} (b n : ℕ)
    (ht : t.RespectsBank B tr) (hb : t.toProto.qdepth ≤ b) (hn : t.toProto.vdepth ≤ n) :
    ∃ t' : FixedProto Θ Y J Z, t'.RespectsBank B tr ∧ t'.toProto.IsSourceFirst ∧
      t'.toProto.qdepth ≤ b ∧ t'.toProto.vdepth ≤ n ∧ t'.toProto.tdepth ≤ t.toProto.tdepth ∧
      (∀ θ, t.toProto.acc f exactVerifier θ ≤ t'.toProto.acc f exactVerifier θ) ∧
      t.toProto.pAcc f exactVerifier q ≤ t'.toProto.pAcc f exactVerifier q :=
  ⟨t.reorder, t.reorder_respectsBank B ht, t.reorder_isSourceFirst, t.reorder_qdepth_le.trans hb,
    t.reorder_vdepth_le.trans hn, t.reorder_tdepth_le, t.reorder_acc_le f,
    pAcc_le_of_acc_le f q (t.reorder_acc_le f)⟩

/-- **Theorem 7 (almost-sure rectangular caps)**: prunes `q`-a.s. `Q ≤ b, N ≤ n` and reorders. -/
theorem thm7_fixed_caps_as [Nonempty Y] {t : FixedProto Θ Y J Z} (b n : ℕ)
    (ht : t.RespectsBank B tr)
    (has : ∀ θ ∈ q.support, t.toProto.haltCaps f exactVerifier θ b n = 1) :
    ∃ t' : FixedProto Θ Y J Z, t'.RespectsBank B tr ∧ t'.toProto.IsSourceFirst ∧
      t'.toProto.qdepth ≤ b ∧ t'.toProto.vdepth ≤ n ∧
      t.toProto.pAcc f exactVerifier q ≤ t'.toProto.pAcc f exactVerifier q := by
  have hpr :=
    FixedProto.as_to_sure_fixed f exactVerifier B tr q t (Classical.arbitrary Y) b n ht has
  obtain ⟨t', hB, hsf, hq, hv, _, _, hp⟩ := thm7_fixed_caps f B tr q b n hpr.1 hpr.2.1 hpr.2.2.1
  exact ⟨t', hB, hsf, hq, hv, hpr.2.2.2.2.1 ▸ hp⟩

/-- **Theorem 7 (total cap `Q + N ≤ C`)**: source-first reordering preserves `tdepth ≤ C`. -/
theorem thm7_fixed_total_cap {t : FixedProto Θ Y J Z} (C : ℕ)
    (ht : t.RespectsBank B tr) (hC : t.toProto.tdepth ≤ C) :
    ∃ t' : FixedProto Θ Y J Z, t'.RespectsBank B tr ∧ t'.toProto.IsSourceFirst ∧
      t'.toProto.tdepth ≤ C ∧ t'.toProto.qdepth ≤ t.toProto.qdepth ∧
      t'.toProto.vdepth ≤ t.toProto.vdepth ∧
      (∀ θ, t.toProto.acc f exactVerifier θ ≤ t'.toProto.acc f exactVerifier θ) ∧
      t.toProto.pAcc f exactVerifier q ≤ t'.toProto.pAcc f exactVerifier q :=
  ⟨t.reorder, t.reorder_respectsBank B ht, t.reorder_isSourceFirst, t.reorder_tdepth_le.trans hC,
    t.reorder_qdepth_le, t.reorder_vdepth_le, t.reorder_acc_le f,
    pAcc_le_of_acc_le f q (t.reorder_acc_le f)⟩

/-- **Theorem 7 (almost-sure total cap)**: prunes `q`-a.s. `Q + N ≤ C` and reorders. -/
theorem thm7_fixed_total_cap_as [Nonempty Y] {t : FixedProto Θ Y J Z} (C : ℕ)
    (ht : t.RespectsBank B tr)
    (has : ∀ θ ∈ q.support, t.toProto.haltTotal f exactVerifier θ C = 1) :
    ∃ t' : FixedProto Θ Y J Z, t'.RespectsBank B tr ∧ t'.toProto.IsSourceFirst ∧
      t'.toProto.tdepth ≤ C ∧
      t.toProto.pAcc f exactVerifier q ≤ t'.toProto.pAcc f exactVerifier q := by
  have hpr :=
    FixedProto.as_to_sure_fixed_total f exactVerifier B tr q t (Classical.arbitrary Y) C ht has
  obtain ⟨t', hB, hsf, hC, _, _, _, hp⟩ := thm7_fixed_total_cap f B tr q C hpr.1 hpr.2.1
  exact ⟨t', hB, hsf, hC, hpr.2.2.2.1 ▸ hp⟩

end Thm7Statements
end ReorderingAndThm7

section FixedValueEq

/-- Budget step function for rectangular caps (`isTot = false`) or total cap (`isTot = true`). -/
def stepBudget (isTot : Bool) : ℕ → Option ℕ := if isTot then totStep else some
private def remBudget (isTot : Bool) (C k : ℕ) : ℕ := if isTot then C - k else C

/-- Unified leaf-value recursion parameterized by total-budget mode `isTot`. -/
def genLeafVal {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (isTot : Bool) (f : Θ → Y → Bool) : ℕ → FixedProto Θ Y J Z → (Θ → ℝ) → ℝ
  | C, .stop _, w => coverageVal f C w | _, .verify _ _, _ => 0
  | C, .call _ K g, w => match stepBudget isTot C with
      | none => 0 | some C' => ∑ z : Z, genLeafVal isTot f C' (g z) fun θ ↦ w θ * (K θ z).toReal
  | C, .rand μ g, w => ∑ z : Z, genLeafVal isTot f C (g z) fun θ ↦ w θ * (μ z).toReal

/-- Expected optimal coverage $\mathbb{E}[V_n(w \mid Z_\sigma)]$ over source-only leaves of `σ`. -/
def FixedProto.leafVal {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (σ : FixedProto Θ Y J Z) (w : Θ → ℝ) : ℝ :=
  genLeafVal false f n σ w

@[simp] lemma FixedProto.leafVal_stop {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (y : Y) (w : Θ → ℝ) :
    (FixedProto.stop y : FixedProto Θ Y J Z).leafVal f n w = coverageVal f n w := by rfl

@[simp] lemma FixedProto.leafVal_verify {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (y : Y) (g : Bool → FixedProto Θ Y J Z) (w : Θ → ℝ) :
    (FixedProto.verify y g : FixedProto Θ Y J Z).leafVal f n w = 0 := by rfl

@[simp] lemma FixedProto.leafVal_call {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (req : J) (K : DiscreteChannel Θ Z)
    (g : Z → FixedProto Θ Y J Z) (w : Θ → ℝ) :
    (FixedProto.call req K g).leafVal f n w =
      ∑ z : Z, (g z).leafVal f n fun θ ↦ w θ * (K θ z).toReal := by rfl

@[simp] lemma FixedProto.leafVal_rand {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (μ : PMF Z) (g : Z → FixedProto Θ Y J Z) (w : Θ → ℝ) :
    (FixedProto.rand μ g).leafVal f n w =
      ∑ z : Z, (g z).leafVal f n fun θ ↦ w θ * (μ z).toReal := by rfl

/-- Optimal coverage under total cap `C`, leaving `C - m` verifications after `m` calls. -/
def FixedProto.totalLeafVal {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (C : ℕ) (σ : FixedProto Θ Y J Z) (w : Θ → ℝ) : ℝ :=
  genLeafVal true f C σ w

section Leaves
variable {Θ Y J : Type*} {Z : Type u}

/-- Transcript leaves of a source-only protocol tree. -/
@[expose] def SourceLeaf : FixedProto Θ Y J Z → Type u
  | .stop _ => PUnit.{u + 1} | .verify _ _ => PEmpty.{u + 1}
  | .call _ _ g | .rand _ g => Σ z : Z, SourceLeaf (g z)

instance instFintypeSourceLeaf [Fintype Z] : ∀ σ : FixedProto Θ Y J Z, Fintype (SourceLeaf σ)
  | .stop _ => inferInstanceAs (Fintype PUnit.{u + 1})
  | .verify _ _ => inferInstanceAs (Fintype PEmpty.{u + 1})
  | .call _ _ g => @Sigma.instFintype Z (fun z ↦ SourceLeaf (g z))
      (fun z ↦ instFintypeSourceLeaf (g z)) inferInstance
  | .rand _ g => @Sigma.instFintype Z (fun z ↦ SourceLeaf (g z))
      (fun z ↦ instFintypeSourceLeaf (g z)) inferInstance

/-- Number of auxiliary calls along a source-only transcript leaf. -/
@[expose] def SourceLeaf.callDepth : ∀ {σ : FixedProto Θ Y J Z}, SourceLeaf σ → ℕ
  | .stop _, _ => 0 | .verify _ _, ℓ => ℓ.elim | .call _ _ _, ⟨_, ℓ⟩ => 1 + ℓ.callDepth
  | .rand _ _, ⟨_, ℓ⟩ => ℓ.callDepth

/-- Conditional likelihood $P(Z_\sigma = \ell \mid \Theta = \theta)$ of leaf `ℓ`. -/
@[expose] def SourceLeaf.likelihood : ∀ {σ : FixedProto Θ Y J Z}, SourceLeaf σ → Θ → ℝ
  | .stop _, _, _ => 1 | .verify _ _, ℓ, _ => ℓ.elim
  | .call _ K _, ⟨z, ℓ⟩, θ => (K θ z).toReal * ℓ.likelihood θ
  | .rand μ _, ⟨z, ℓ⟩, θ => (μ z).toReal * ℓ.likelihood θ

lemma SourceLeaf.likelihood_nonneg :
    ∀ {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ) (θ : Θ), 0 ≤ ℓ.likelihood θ
  | .stop _, _, _ => zero_le_one | .verify _ _, ℓ, _ => ℓ.elim
  | .call _ _ _, ⟨_, ℓ⟩, θ | .rand _ _, ⟨_, ℓ⟩, θ =>
      mul_nonneg ENNReal.toReal_nonneg (SourceLeaf.likelihood_nonneg ℓ θ)

/-- Marginal probability $P(Z_\sigma = \ell)$ of source-only leaf `ℓ` under prior `q`. -/
@[expose] def leafProb [Fintype Θ] (q : PMF Θ) {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * ℓ.likelihood θ

lemma leafProb_nonneg [Fintype Θ] (q : PMF Θ) {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ) :
    0 ≤ leafProb q ℓ :=
  sum_nonneg fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg (ℓ.likelihood_nonneg θ)

/-- Posterior $q(\cdot \mid Z_\sigma = \ell)$ on `Θ` at leaf `ℓ` (defaulting to `q` if null). -/
@[expose] def condPrior [Fintype Θ] (q : PMF Θ) {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ) :
    PMF Θ :=
  if h : 0 < leafProb q ℓ then
    weightPMF (fun θ ↦ (q θ).toReal * ℓ.likelihood θ)
      (fun θ ↦ mul_nonneg ENNReal.toReal_nonneg (ℓ.likelihood_nonneg θ)) h
  else q

end Leaves

private lemma leafProb_mul_coverageVal {Θ Y J : Type*} {Z : Type u} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ) :
    leafProb q ℓ * coverageVal f n (fun θ ↦ (condPrior q ℓ θ).toReal) =
      coverageVal f n fun θ ↦ (q θ).toReal * ℓ.likelihood θ := by
  by_cases hpos : 0 < leafProb q ℓ
  · rw [← coverageVal_smul f n (leafProb_nonneg q ℓ)]; congr 1; funext θ
    simp only [condPrior, hpos, ↓reduceDIte]
    rw [weightPMF_toReal (fun θ ↦ (q θ).toReal * ℓ.likelihood θ)
      (fun θ ↦ mul_nonneg ENNReal.toReal_nonneg (ℓ.likelihood_nonneg θ)) hpos θ]
    exact mul_div_cancel₀ _ hpos.ne'
  · have hprob0 : leafProb q ℓ = 0 := le_antisymm (not_lt.mp hpos) (leafProb_nonneg q ℓ)
    have hterm0 : ∀ θ : Θ, (q θ).toReal * ℓ.likelihood θ = 0 := fun θ ↦
      (sum_eq_zero_iff_of_nonneg fun θ' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (ℓ.likelihood_nonneg θ')).mp hprob0 θ (mem_univ θ)
    simp_rw [hprob0, zero_mul, hterm0]
    exact (le_antisymm ((coverageVal_le_sum f n fun _ ↦ le_rfl).trans_eq (by simp))
      (coverageVal_nonneg f n fun _ ↦ le_rfl)).symm

private abbrev remOk {Θ Y J Z : Type*} [Fintype Z] (isTot : Bool) (C : ℕ)
    (t : FixedProto Θ Y J Z) : Prop :=
  if isTot then t.toProto.tdepth ≤ C else t.toProto.vdepth ≤ C

private lemma stepBudget_call {Θ Y J Z : Type*} [Fintype Z] {isTot : Bool} {C : ℕ}
    {req : J} {K : DiscreteChannel Θ Z} {g : Z → FixedProto Θ Y J Z}
    (h : isTot = true → (FixedProto.call req K g).toProto.tdepth ≤ C) :
    ∃ C', stepBudget isTot C = some C' ∧ (isTot = true → ∀ z, (g z).toProto.tdepth ≤ C') ∧
      (∀ k, remBudget isTot C' k = remBudget isTot C (k + 1)) ∧
      (∀ g' : Z → FixedProto Θ Y J Z, (∀ z, remOk isTot C' (g' z)) →
        remOk isTot C (.call req K g')) := by
  cases isTot
  · exact ⟨C, rfl, fun hc ↦ Bool.noConfusion hc, fun _ ↦ rfl,
      fun g' hg' ↦ Finset.sup_le fun z _ ↦ hg' z⟩
  · have h1 := h rfl; simp only [FixedProto.toProto_call, Proto.tdepth_call] at h1
    cases C with
    | zero => omega
    | succ C' => exact ⟨C', rfl, fun _ z ↦ by
        have := Finset.le_sup (f := fun z' ↦ (g z').toProto.tdepth) (mem_univ z); omega,
        fun k ↦ by simp [remBudget], fun g' hg' ↦
          (Nat.add_le_add_left (Finset.sup_le fun z _ ↦ hg' z) 1).trans_eq (Nat.add_comm 1 C')⟩

private lemma genLeafVal_eq_sum_likelihood {Θ Y J : Type*} {Z : Type u} [Fintype Θ] [Fintype Y]
    [Fintype Z] (isTot : Bool) (f : Θ → Y → Bool) :
    ∀ (C : ℕ) {σ : FixedProto Θ Y J Z}, σ.IsSourceOnly → (isTot = true → σ.toProto.tdepth ≤ C) →
      ∀ w : Θ → ℝ, genLeafVal isTot f C σ w =
        ∑ ℓ : SourceLeaf σ,
          coverageVal f (remBudget isTot C ℓ.callDepth) fun θ ↦ w θ * ℓ.likelihood θ
  | C, .stop _, _, _, w => by
      change coverageVal f C w =
        ∑ _ : PUnit.{u + 1}, coverageVal f (remBudget isTot C 0) fun θ ↦ w θ * 1
      simp [remBudget]
  | _, .verify _ _, hσ, _, _ => hσ.elim
  | C, .call req K g, hσ, htd, w => by
      obtain ⟨C', hs, htd', hrb, _⟩ := stepBudget_call htd
      simp only [genLeafVal, hs, SourceLeaf, Fintype.sum_sigma]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [genLeafVal_eq_sum_likelihood isTot f C' (hσ z) (fun ht ↦ htd' ht z)]
      exact sum_congr rfl fun ℓ _ ↦ by
        simp only [hrb ℓ.callDepth, SourceLeaf.callDepth, SourceLeaf.likelihood, add_comm 1,
          mul_assoc]
  | C, .rand μ g, hσ, htd, w => by
      simp only [genLeafVal, SourceLeaf, Fintype.sum_sigma]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [genLeafVal_eq_sum_likelihood isTot f C (hσ z) fun ht ↦ mem_sup_le z (htd ht)]
      exact sum_congr rfl fun ℓ _ ↦ by
        simp only [SourceLeaf.callDepth, SourceLeaf.likelihood, mul_assoc]

/-- `leafVal` equals $\mathbb{E}[V_n(q(\cdot \mid Z_\sigma))]$ over source-only leaves. -/
theorem leafVal_eq_sum_condPrior {Θ Y J : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) {σ : FixedProto Θ Y J Z} (hσ : σ.IsSourceOnly) :
    σ.leafVal f n (fun θ ↦ (q θ).toReal) =
      ∑ ℓ : SourceLeaf σ, leafProb q ℓ * coverageVal f n fun θ ↦ (condPrior q ℓ θ).toReal := by
  have h := genLeafVal_eq_sum_likelihood false f n hσ (fun hc ↦ by cases hc) fun θ ↦ (q θ).toReal
  simp only [remBudget, Bool.false_eq_true, ↓reduceIte] at h
  exact h.trans (sum_congr rfl fun ℓ _ ↦ (leafProb_mul_coverageVal f n q ℓ).symm)

/-- `totalLeafVal` equals $\mathbb{E}[V_{C - Q}(q(\cdot \mid Z_\sigma))]$ over leaves. -/
theorem totalLeafVal_eq_sum_condPrior {Θ Y J : Type*} {Z : Type u} [Fintype Θ] [Fintype Y]
    [Fintype Z] (f : Θ → Y → Bool) (C : ℕ) (q : PMF Θ) {σ : FixedProto Θ Y J Z}
    (hσ : σ.IsSourceOnly) (htd : σ.toProto.tdepth ≤ C) :
    σ.totalLeafVal f C (fun θ ↦ (q θ).toReal) =
      ∑ ℓ : SourceLeaf σ,
        leafProb q ℓ * coverageVal f (C - ℓ.callDepth) fun θ ↦ (condPrior q ℓ θ).toReal := by
  have h := genLeafVal_eq_sum_likelihood true f C hσ (fun _ ↦ htd) fun θ ↦ (q θ).toReal
  simp only [remBudget, ↓reduceIte] at h
  exact h.trans (sum_congr rfl fun ℓ _ ↦ (leafProb_mul_coverageVal f _ q ℓ).symm)

private def FixedProto.sourcePrefix {Θ Y J Z : Type*} (d : Y) :
    FixedProto Θ Y J Z → FixedProto Θ Y J Z
  | .stop y => .stop y | .verify _ _ => .stop d
  | .call r K g => .call r K fun z ↦ sourcePrefix d (g z)
  | .rand μ g => .rand μ fun z ↦ sourcePrefix d (g z)

private lemma sourcePrefix_spec {Θ Y J Z : Type*} [Fintype Z] (d : Y) (B : FixedBank Θ J Z) :
    ∀ {t : FixedProto Θ Y J Z} {tr : List (J × Z)}, t.RespectsBank B tr →
      (t.sourcePrefix d).RespectsBank B tr ∧ (t.sourcePrefix d).IsSourceOnly ∧
        (t.sourcePrefix d).toProto.qdepth ≤ t.toProto.qdepth ∧
        (t.sourcePrefix d).toProto.tdepth ≤ t.toProto.tdepth
  | .stop _, _, _ => ⟨trivial, trivial, le_rfl, le_rfl⟩
  | .verify _ _, _, _ => ⟨trivial, trivial, Nat.zero_le _, Nat.zero_le _⟩
  | .call _ _ _, _, ht => have h := fun z ↦ sourcePrefix_spec d B (ht.2.2 z)
      ⟨⟨ht.1, ht.2.1, fun z ↦ (h z).1⟩, fun z ↦ (h z).2.1,
        Nat.add_le_add_left (Finset.sup_le fun z _ ↦ le_sup_univ z (h z).2.2.1) 1,
        Nat.add_le_add_left (Finset.sup_le fun z _ ↦ le_sup_univ z (h z).2.2.2) 1⟩
  | .rand _ _, _, ht => have h := fun z ↦ sourcePrefix_spec d B (ht z)
      ⟨fun z ↦ (h z).1, fun z ↦ (h z).2.1, Finset.sup_le fun z _ ↦ le_sup_univ z (h z).2.2.1,
        Finset.sup_le fun z _ ↦ le_sup_univ z (h z).2.2.2⟩

private lemma acc_le_genLeafVal_of_sourceFirst {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y]
    [Nonempty Y] [Fintype Z] (isTot : Bool) (f : Θ → Y → Bool) (d : Y) :
    ∀ (C : ℕ) (t : FixedProto Θ Y J Z) (w : Θ → ℝ),
      t.toProto.IsSourceFirst → remOk isTot C t → (∀ θ, 0 ≤ w θ) →
      ∑ θ : Θ, w θ * t.toProto.acc f exactVerifier θ ≤ genLeafVal isTot f C (t.sourcePrefix d) w
  | C, .stop out, w, _, _, _ => by
      let L : ListCand Y C := ⟨{out}, by simp⟩
      have hcov : ∀ θ : Θ, (if f θ out then (1 : ℝ) else 0) = cov f θ L.val := fun θ ↦ by simp [L]
      simp only [FixedProto.toProto_stop, Proto.acc_stop, FixedProto.sourcePrefix, genLeafVal]
      simp_rw [hcov]; exact sum_cov_le_coverageVal f C w L
  | C, .verify y g, w, hsf, hrem, hw => by
      have hto : (FixedProto.verify y g).toProto.IsTargetOnly := hsf
      have hv : (FixedProto.verify (Θ := Θ) (J := J) y g).toProto.vdepth ≤ C := by
        cases isTot
        · exact hrem
        · change (FixedProto.verify y g).toProto.tdepth ≤ C at hrem
          rwa [proto_tdepth_eq_vdepth_of_isTargetOnly hto] at hrem
      simp_rw [← Proto.succ_eq_acc_of_vdepth_le f exactVerifier hv]
      exact (prop1_upper_blind f exactVerifier _ hto.isBlind w hw C).trans_eq
        (Vg_exactVerifier_eq f C hw)
  | C, .call req K g, w, hsf, hrem, hw => by
      obtain ⟨C', hs, hrem'⟩ : ∃ C', stepBudget isTot C = some C' ∧ ∀ z, remOk isTot C' (g z) := by
        cases isTot
        · exact ⟨C, rfl, fun z ↦ mem_sup_le z hrem⟩
        · obtain ⟨C', hs, htd, _, _⟩ :=
            stepBudget_call (req := req) (K := K) (g := g) fun _ ↦ hrem
          exact ⟨C', hs, fun z ↦ htd rfl z⟩
      simp only [FixedProto.toProto_call, Proto.acc_call, FixedProto.sourcePrefix, genLeafVal, hs]
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_le_sum fun z _ ↦ (sum_congr rfl fun θ _ ↦ (mul_assoc _ _ _).symm).trans_le
        (acc_le_genLeafVal_of_sourceFirst isTot f d C' (g z) _ (hsf z) (hrem' z)
          fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
  | C, .rand μ g, w, hsf, hrem, hw => by
      simp only [FixedProto.toProto_rand, Proto.acc_rand, FixedProto.sourcePrefix, genLeafVal]
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_le_sum fun z _ ↦ (sum_congr rfl fun θ _ ↦ (mul_assoc _ _ _).symm).trans_le
        (acc_le_genLeafVal_of_sourceFirst isTot f d C (g z) _ (hsf z)
          (by cases isTot <;> exact mem_sup_le z hrem)
          fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)

private lemma exists_ofTargetProto {Θ Y J Z : Type*} (B : FixedBank Θ J Z) (tr : List (J × Z)) :
    ∀ {t : Proto Θ Y Z}, t.IsTargetOnly →
      ∃ u : FixedProto Θ Y J Z, u.toProto = t ∧ u.RespectsBank B tr
  | .stop out, _ => ⟨.stop out, rfl, trivial⟩
  | .verify y _, ht => by
      obtain ⟨uT, hT1, hT2⟩ := exists_ofTargetProto B tr ht.1
      obtain ⟨uF, hF1, hF2⟩ := exists_ofTargetProto B tr ht.2
      exact ⟨.verify y fun a ↦ if a then uT else uF,
        by simp only [FixedProto.toProto_verify]; congr 1; funext a; cases a <;> simp [hT1, hF1],
        hT2, hF2⟩
  | .call _ _, ht => ht.elim
  | .rand μ _, ht => by
      choose u hu using fun z ↦ exists_ofTargetProto B tr (ht z)
      exact ⟨.rand μ u, by simp only [FixedProto.toProto_rand]; congr 1; exact funext fun z ↦
        (hu z).1, fun z ↦ (hu z).2⟩

private lemma exists_attachGenVerify {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (isTot : Bool) (f : Θ → Y → Bool) (B : FixedBank Θ J Z) :
    ∀ (C : ℕ) {σ : FixedProto Θ Y J Z} {tr : List (J × Z)} {w : Θ → ℝ},
      σ.IsSourceOnly → (isTot = true → σ.toProto.tdepth ≤ C) → σ.RespectsBank B tr →
      (∀ θ, 0 ≤ w θ) →
      ∃ t : FixedProto Θ Y J Z, t.RespectsBank B tr ∧ t.toProto.qdepth ≤ σ.toProto.qdepth ∧
        remOk isTot C t ∧ ∑ θ : Θ, w θ * t.toProto.acc f exactVerifier θ = genLeafVal isTot f C σ w
  | C, .stop _, tr, w, _, _, _, hw => by
      obtain ⟨t₀, hto, hv₀, hq₀, _, hacc₀⟩ := prop1_attain (Z := Z) f w hw C
      obtain ⟨t, htP, htB⟩ := exists_ofTargetProto (J := J) B tr hto
      refine ⟨t, htB, by rw [htP]; exact hq₀.le.trans (Nat.zero_le _), ?_,
        by simpa only [htP, genLeafVal] using hacc₀⟩
      cases isTot
      · change t.toProto.vdepth ≤ C; rwa [htP]
      · change t.toProto.tdepth ≤ C; rwa [htP, proto_tdepth_eq_vdepth_of_isTargetOnly hto]
  | _, .verify _ _, _, _, hσ, _, _, _ => hσ.elim
  | C, .call req K next, tr, w, hσ, htd, hB, hw => by
      obtain ⟨C', hs, htd', _, hrem'⟩ := stepBudget_call htd
      choose g hg using fun z ↦ exists_attachGenVerify isTot f B C' (hσ z) (fun ht ↦ htd' ht z)
        (hB.2.2 z) fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      refine ⟨.call req K g, ⟨hB.1, hB.2.1, fun z ↦ (hg z).1⟩,
        Nat.add_le_add_left (Finset.sup_le fun z _ ↦ le_sup_univ z (hg z).2.1) 1,
        hrem' g fun z ↦ (hg z).2.2.1, ?_⟩
      simp only [genLeafVal, hs, FixedProto.toProto_call, Proto.acc_call]
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun z _ ↦ (sum_congr rfl fun θ _ ↦ (mul_assoc _ _ _).symm).trans
        (hg z).2.2.2
  | C, .rand μ next, tr, w, hσ, htd, hB, hw => by
      choose g hg using fun z ↦ exists_attachGenVerify isTot f B C (hσ z)
        (fun ht ↦ mem_sup_le z (htd ht)) (hB z) fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      refine ⟨.rand μ g, fun z ↦ (hg z).1, Finset.sup_le fun z _ ↦ le_sup_univ z (hg z).2.1, ?_, ?_⟩
      · cases isTot <;> exact Finset.sup_le fun z _ ↦ (hg z).2.2.1
      · simp only [FixedProto.toProto_rand, Proto.acc_rand, genLeafVal]
        simp_rw [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun z _ ↦ (sum_congr rfl fun θ _ ↦ (mul_assoc _ _ _).symm).trans
          (hg z).2.2.2

private lemma fixed_gen_value_eq {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (isTot : Bool) (f : Θ → Y → Bool) (B : FixedBank Θ J Z) (q : PMF Θ) (b C : ℕ)
    (hre : ∀ t : FixedProto Θ Y J Z, t.RespectsBank B [] →
      (isTot = false → t.toProto.qdepth ≤ b) → remOk isTot C t →
      ∃ t', t'.RespectsBank B [] ∧ t'.toProto.IsSourceFirst ∧
        (isTot = false → t'.toProto.qdepth ≤ b) ∧ remOk isTot C t' ∧
        t.toProto.pAcc f exactVerifier q ≤ t'.toProto.pAcc f exactVerifier q) :
    sSup {x : ℝ | ∃ t : FixedProto Θ Y J Z, t.RespectsBank B [] ∧
        (isTot = false → t.toProto.qdepth ≤ b) ∧ remOk isTot C t ∧
        x = t.toProto.pAcc f exactVerifier q} =
      sSup {x : ℝ | ∃ σ : FixedProto Θ Y J Z, σ.RespectsBank B [] ∧ σ.IsSourceOnly ∧
        (isTot = false → σ.toProto.qdepth ≤ b) ∧ (isTot = true → σ.toProto.tdepth ≤ C) ∧
        x = ∑ ℓ : SourceLeaf σ, leafProb q ℓ *
          coverageVal f (remBudget isTot C ℓ.callDepth) fun θ ↦ (condPrior q ℓ θ).toReal} := by
  let d := Classical.arbitrary Y
  set S1 := {x : ℝ | ∃ t : FixedProto Θ Y J Z, t.RespectsBank B [] ∧
    (isTot = false → t.toProto.qdepth ≤ b) ∧ remOk isTot C t ∧
    x = t.toProto.pAcc f exactVerifier q}
  set S2 := {x : ℝ | ∃ σ : FixedProto Θ Y J Z, σ.RespectsBank B [] ∧ σ.IsSourceOnly ∧
    (isTot = false → σ.toProto.qdepth ≤ b) ∧ (isTot = true → σ.toProto.tdepth ≤ C) ∧
    x = ∑ ℓ : SourceLeaf σ, leafProb q ℓ *
      coverageVal f (remBudget isTot C ℓ.callDepth) fun θ ↦ (condPrior q ℓ θ).toReal}
  have hne1 : S1.Nonempty := ⟨_, .stop d, trivial, fun _ ↦ Nat.zero_le _,
    by cases isTot <;> exact Nat.zero_le _, rfl⟩
  have hne2 : S2.Nonempty := ⟨_, .stop d, trivial, trivial, fun _ ↦ Nat.zero_le _,
    fun _ ↦ Nat.zero_le _, rfl⟩
  have hbdd1 : BddAbove S1 :=
    ⟨1, by rintro _ ⟨t, _, _, _, rfl⟩; exact proto_pAcc_le_one f exactVerifier t.toProto q⟩
  have hRtoL : ∀ x ∈ S2, x ∈ S1 := by
    rintro _ ⟨σ, hσB, hσso, hqb, htd, rfl⟩
    obtain ⟨t, htB, htq, htr, htacc⟩ := exists_attachGenVerify isTot f B C hσso htd hσB
      (w := fun θ ↦ (q θ).toReal) fun _ ↦ ENNReal.toReal_nonneg
    have h := (genLeafVal_eq_sum_likelihood isTot f C hσso htd fun θ ↦ (q θ).toReal).trans
      (sum_congr rfl fun ℓ _ ↦ (leafProb_mul_coverageVal f _ q ℓ).symm)
    exact ⟨t, htB, fun hc ↦ htq.trans (hqb hc), htr, by rw [← h, ← htacc, ← Proto.pAcc_def]⟩
  have hbdd2 : BddAbove S2 := ⟨1, fun x hx ↦ by
    obtain ⟨t, _, _, _, rfl⟩ := hRtoL x hx; exact proto_pAcc_le_one f exactVerifier t.toProto q⟩
  refine le_antisymm (csSup_le hne1 ?_) (csSup_le hne2 fun x hx ↦ le_csSup hbdd1 (hRtoL x hx))
  rintro _ ⟨t, htB, hqb, hdb, rfl⟩
  obtain ⟨t', ht'B, ht'sf, ht'q, ht'db, hp⟩ := hre t htB hqb hdb
  have hpre := sourcePrefix_spec d B ht'B
  have hσle : t'.toProto.pAcc f exactVerifier q ≤
      genLeafVal isTot f C (t'.sourcePrefix d) fun θ ↦ (q θ).toReal := by
    rw [Proto.pAcc_def]
    exact acc_le_genLeafVal_of_sourceFirst isTot f d C t' _ ht'sf ht'db
      fun _ ↦ ENNReal.toReal_nonneg
  have htd : isTot = true → (t'.sourcePrefix d).toProto.tdepth ≤ C := fun ht ↦ by
    subst ht; exact hpre.2.2.2.trans ht'db
  refine (hp.trans hσle).trans ?_
  rw [genLeafVal_eq_sum_likelihood isTot f C hpre.2.1 htd]; simp_rw [← leafProb_mul_coverageVal]
  exact le_csSup hbdd2 ⟨_, hpre.1, hpre.2.1, fun hc ↦ hpre.2.2.1.trans (ht'q hc), htd, rfl⟩

/-- **Equation (8) (`eq:fixedvalue`)**: optimal interleaved accuracy under caps `Q ≤ b`, `N ≤ n`
equals the supremum over source-only policies `σ` of
$\mathbb{E}[V_n(q(\cdot \mid Z_\sigma))]$. -/
theorem fixed_value_eq {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (B : FixedBank Θ J Z) (q : PMF Θ) (b n : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto Θ Y J Z, t.RespectsBank B [] ∧
        t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧ x = t.toProto.pAcc f exactVerifier q} =
      sSup {x : ℝ | ∃ σ : FixedProto Θ Y J Z, σ.RespectsBank B [] ∧ σ.IsSourceOnly ∧
        σ.toProto.qdepth ≤ b ∧ x = ∑ ℓ : SourceLeaf σ,
          leafProb q ℓ * coverageVal f n fun θ ↦ (condPrior q ℓ θ).toReal} := by
  have h := fixed_gen_value_eq false f B q b n fun t htB hqb hdb ↦ by
    obtain ⟨t', h1, hsf, h3, h4, _, _, h7⟩ := thm7_fixed_caps f B [] q b n htB (hqb rfl) hdb
    exact ⟨t', h1, hsf, fun _ ↦ h3, h4, h7⟩
  simp only [remOk, remBudget, Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, forall_true_left,
    true_and] at h
  exact h

/-- **Total-cap value representation (`Q + N ≤ C`)**: optimal interleaved accuracy equals the
supremum over source-only policies `σ` of
$\mathbb{E}[V_{C - Q}(q(\cdot \mid Z_\sigma))]$. -/
theorem fixed_total_value_eq {Θ Y J Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (B : FixedBank Θ J Z) (q : PMF Θ) (C : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto Θ Y J Z, t.RespectsBank B [] ∧
        t.toProto.tdepth ≤ C ∧ x = t.toProto.pAcc f exactVerifier q} =
      sSup {x : ℝ | ∃ σ : FixedProto Θ Y J Z, σ.RespectsBank B [] ∧ σ.IsSourceOnly ∧
        σ.toProto.tdepth ≤ C ∧ x = ∑ ℓ : SourceLeaf σ,
          leafProb q ℓ * coverageVal f (C - ℓ.callDepth) fun θ ↦ (condPrior q ℓ θ).toReal} := by
  have h := fixed_gen_value_eq true f B q C C fun t htB _ hdb ↦ by
    obtain ⟨t', h1, hsf, h3, _, _, _, h7⟩ := thm7_fixed_total_cap f B [] q C htB hdb
    exact ⟨t', h1, hsf, fun hc ↦ Bool.noConfusion hc, h3, h7⟩
  simp only [remOk, remBudget, Bool.true_eq_false, IsEmpty.forall_iff, true_and, ↓reduceIte,
    forall_true_left] at h
  exact h

end FixedValueEq

section AppendixGBoundaries

/-- The three binary source masks `{2, 3}`, `{1}`, and `{3}` on `Fin 4` of Appendix G. -/
def adaptMask : Fin 3 → Fin 4 → Bool
  | 0, θ => decide (θ = 2 ∨ θ = 3) | 1, θ => decide (θ = 1) | 2, θ => decide (θ = 3)

/-- Fixed deterministic mask bank over `Fin 4` exposing all three masks. -/
def adaptBank : FixedBank (Fin 4) (Fin 3) Bool where
  avail := fun _ _ ↦ True; kernel := fun _ j θ ↦ PMF.pure (adaptMask j θ)

private def adaptCell (j₁ j₂ : Fin 3) (b₁ b₂ : Bool) : Finset (Fin 4) :=
  univ.filter fun θ ↦ adaptMask j₁ θ = b₁ ∧ adaptMask j₂ θ = b₂

private lemma adaptCell_sum_acc_le_one {j₁ j₂ : Fin 3} (b₁ b₂ : Bool) :
    ∀ {t : FixedProto (Fin 4) (Fin 4) (Fin 3) Bool} {tr : List (Fin 3 × Bool)},
      t.RespectsBank adaptBank tr → t.CallsSubset {j₁, j₂} → t.toProto.vdepth = 0 →
      ∑ θ ∈ adaptCell j₁ j₂ b₁ b₂, t.toProto.acc uniqAcc exactVerifier θ ≤ 1
  | .stop out, _, _, _, _ => by
      simp only [FixedProto.toProto_stop, Proto.acc_stop, uniqAcc_eq_true]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
        split_ifs <;> norm_num).trans_eq (by simp)
  | .verify _ _, _, _, _, hv => by simp at hv
  | .call req K g, _, ht, hsub, hv => by
      simp only [FixedProto.toProto_call, Proto.vdepth_call] at hv
      let b₀ : Bool := if req = j₁ then b₁ else b₂
      have hacc : ∀ θ ∈ adaptCell j₁ j₂ b₁ b₂,
          (FixedProto.call req K g).toProto.acc uniqAcc exactVerifier θ =
            (g b₀).toProto.acc uniqAcc exactVerifier θ := fun θ hθ ↦ by
        obtain ⟨hm1, hm2⟩ := (mem_filter.mp hθ).2
        have hm : adaptMask req θ = b₀ := by
          rcases mem_insert.mp hsub.1 with rfl | hr2
          · simp [b₀, hm1]
          · obtain rfl := mem_singleton.mp hr2; by_cases h : req = j₁ <;> simp [b₀, h, hm1, hm2]
        simp [ht.2.1, adaptBank, hm]; cases b₀ <;> simp
      rw [sum_congr rfl hacc]
      exact adaptCell_sum_acc_le_one b₁ b₂ (ht.2.2 b₀) (hsub.2 b₀)
        (Nat.eq_zero_of_le_zero ((Finset.le_sup (mem_univ b₀)).trans_eq hv))
  | .rand μ g, _, ht, hsub, hv => by
      simp only [FixedProto.toProto_rand, Proto.vdepth_rand, Proto.acc_rand] at hv ⊢
      rw [sum_comm]; simp_rw [← mul_sum]
      exact (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (adaptCell_sum_acc_le_one b₁ b₂
        (ht z) (hsub z) (Nat.eq_zero_of_le_zero ((Finset.le_sup (mem_univ z)).trans_eq hv)))
        ENNReal.toReal_nonneg).trans_eq (by simp only [mul_one, μ.sum_toReal_eq_one])

private lemma callsSubset_mono {Θ Y J Z : Type*} {S₁ S₂ : Finset J} (h : S₁ ⊆ S₂) :
    ∀ {t : FixedProto Θ Y J Z}, t.CallsSubset S₁ → t.CallsSubset S₂
  | .stop _, _ => trivial | .verify _ _, ht => ⟨callsSubset_mono h ht.1, callsSubset_mono h ht.2⟩
  | .call _ _ _, ht => ⟨h ht.1, fun z ↦ callsSubset_mono h (ht.2 z)⟩
  | .rand _ _, ht => fun z ↦ callsSubset_mono h (ht z)

/-- **Appendix G (`app:fixed`, source-adaptivity boundary)**: on uniform `Fin 4` with `n = 0`, an
adaptive 2-call policy reaches accuracy `1`, whereas any fixed 2-mask subset reaches `≤ 3 / 4`. -/
theorem fixed_adaptivity_boundary :
    let q4 := PMF.uniformFintype (Fin 4)
    (∃ t : FixedProto (Fin 4) (Fin 4) (Fin 3) Bool, t.RespectsBank adaptBank [] ∧ t.IsSourceOnly ∧
      t.toProto.qdepth ≤ 2 ∧ t.toProto.vdepth = 0 ∧ t.toProto.pAcc uniqAcc exactVerifier q4 = 1) ∧
    (∀ (S : Finset (Fin 3)), S.card ≤ 2 → ∀ t : FixedProto (Fin 4) (Fin 4) (Fin 3) Bool,
      t.RespectsBank adaptBank [] → t.CallsSubset S → t.toProto.vdepth = 0 →
      t.toProto.pAcc uniqAcc exactVerifier q4 ≤ 3 / 4) := by
  dsimp only; refine ⟨?_, ?_⟩
  · let t : FixedProto (Fin 4) (Fin 4) (Fin 3) Bool := .call 0 (adaptBank.kernel [] 0) fun b0 ↦
      if b0 then .call 2 (adaptBank.kernel [(0, true)] 2) fun b2 ↦ .stop (if b2 then 3 else 2)
      else .call 1 (adaptBank.kernel [(0, false)] 1) fun b1 ↦ .stop (if b1 then 1 else 0)
    refine ⟨t, ⟨trivial, rfl, fun b0 ↦ by cases b0 <;> exact ⟨trivial, rfl, fun _ ↦ trivial⟩⟩,
      fun b0 ↦ by cases b0 <;> exact fun _ ↦ trivial, by simp [t, adaptBank],
      by simp [t, adaptBank], ?_⟩
    have hall : ∀ θ : Fin 4, t.toProto.acc uniqAcc exactVerifier θ = 1 := fun θ ↦ by
      fin_cases θ <;> simp [t, adaptBank, adaptMask]
    simp [Proto.pAcc_def, hall]
  · intro S hS t htB hsub hv
    obtain ⟨j₁, j₂, hsub12⟩ :=
      (by decide : ∀ S' : Finset (Fin 3), S'.card ≤ 2 → ∃ a b : Fin 3, S' ⊆ {a, b}) S hS
    have hpart : ∑ θ : Fin 4, t.toProto.acc uniqAcc exactVerifier θ = ∑ p : Bool × Bool,
        ∑ θ ∈ adaptCell j₁ j₂ p.1 p.2, t.toProto.acc uniqAcc exactVerifier θ := by
      rw [← sum_fiberwise (s := univ) (g := fun θ : Fin 4 ↦ (adaptMask j₁ θ, adaptMask j₂ θ))]
      exact sum_congr rfl fun ⟨b₁, b₂⟩ _ ↦
        sum_congr (by ext θ; simp [adaptCell, Prod.mk.injEq]) fun _ _ ↦ rfl
    let nonEmpty := univ.filter fun p : Bool × Bool ↦ (adaptCell j₁ j₂ p.1 p.2).Nonempty
    have hcard : nonEmpty.card ≤ 3 := by
      dsimp only [nonEmpty]; fin_cases j₁ <;> fin_cases j₂ <;> decide
    have hsum_cells : (∑ p : Bool × Bool,
        ∑ θ ∈ adaptCell j₁ j₂ p.1 p.2, t.toProto.acc uniqAcc exactVerifier θ) ≤ 3 := by
      rw [← sum_subset (s₁ := nonEmpty) (filter_subset _ _) fun p _ hp ↦ by
        simp only [nonEmpty, mem_filter, mem_univ, true_and] at hp
        rw [Finset.not_nonempty_iff_eq_empty.mp hp, sum_empty]]
      exact (sum_le_sum fun p _ ↦ adaptCell_sum_acc_le_one p.1 p.2 htB
        (callsSubset_mono hsub12 hsub) hv).trans
        (by simpa [nonEmpty] using (Nat.cast_le (α := ℝ)).mpr hcard)
    simp only [Proto.pAcc_def, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Nat.cast_ofNat, ← mul_sum]; rw [hpart]; linarith

/-- Prior `(1 - 2p, p, p)` on `Fin 3` for the expected-call and information boundary. -/
def infoBoundaryPrior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : PMF (Fin 3) :=
  PMF.ofFintype (fun θ : Fin 3 ↦ ENNReal.ofReal (if θ = 0 then 1 - 2 * p else p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ by split_ifs <;> linarith, Fin.sum_univ_three]
    have hne1 : (1 : Fin 3) ≠ 0 := by decide
    have hne2 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hne1, hne2, ↓reduceIte]; rw [show 1 - 2 * p + p + p = 1 by ring, ENNReal.ofReal_one])

@[simp] lemma toReal_infoBoundaryPrior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (θ : Fin 3) :
    (infoBoundaryPrior hp0 hp1 θ).toReal = if θ = 0 then 1 - 2 * p else p := by
  have h0 : 0 ≤ if θ = 0 then 1 - 2 * p else p := by split_ifs <;> linarith
  simp [infoBoundaryPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal h0]

/-- Single deterministic binary source `Z = decide (θ = 2)` on `Fin 3`. -/
def infoBoundaryKernel : DiscreteChannel (Fin 3) Bool := fun θ ↦ PMF.pure (decide (θ = 2))

/-- Fixed source bank over `Fin 3` exposing only `infoBoundaryKernel`. -/
def infoBoundaryBank (J : Type*) : FixedBank (Fin 3) J Bool where
  avail := fun _ _ ↦ True; kernel := fun _ _ ↦ infoBoundaryKernel

/-- Strict concavity inequality `2 * p < binEntropyBase2 p` for `0 < p < 1 / 2`. -/
theorem two_mul_lt_h2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    2 * p < binEntropyBase2 p := by
  have hcc := Real.strictConcave_binEntropy.2 (x := (0 : ℝ)) (y := (2⁻¹ : ℝ))
    (by simp) (by constructor <;> norm_num) (by norm_num) (show 0 < 1 - 2 * p by linarith)
    (show 0 < 2 * p by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero, Real.binEntropy_two_inv] at hcc
  rw [show 2 * p * 2⁻¹ = p by ring] at hcc
  rw [binEntropyBase2_def]
  exact (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr hcc

private lemma fin3_targetOnly_eq_zero {Z : Type*} [Fintype Z] {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hc : 0 ≤ c) {t : Proto (Fin 3) (Fin 3) Z}
    (hto : t.IsTargetOnly) (hv : t.vdepth ≤ 1)
    (hfull : ∑ θ : Fin 3, (c * (infoBoundaryPrior hp0 hp1 θ).toReal) *
      t.acc uniqAcc exactVerifier θ = c) : c = 0 := by
  rcases eq_or_lt_of_le hc with rfl | hcpos; · rfl
  exfalso; let w : Fin 3 → ℝ := fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal
  have hwp : ∀ θ : Fin 3, 0 < w θ := fun θ ↦ mul_pos hcpos (by fin_cases θ <;> simp <;> linarith)
  simp_rw [← Proto.succ_eq_acc_of_vdepth_le uniqAcc exactVerifier hv] at hfull
  have hup := (prop1_upper_blind uniqAcc exactVerifier t hto.isBlind w
    (fun θ ↦ (hwp θ).le) 1).trans_eq (Vg_exactVerifier_eq uniqAcc 1 fun θ ↦ (hwp θ).le)
  obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal uniqAcc 1 w
  obtain ⟨θ₀, _, hθ₀⟩ := exists_mem_notMem_of_card_lt_card
    (by have := L.card_le; simp only [card_univ, Fintype.card_fin]; omega :
      L.val.card < (univ : Finset (Fin 3)).card)
  have hle : ∑ θ : Fin 3, w θ * cov uniqAcc θ L.val ≤ ∑ θ ∈ univ.erase θ₀, w θ := by
    rw [← add_sum_erase (s := (univ : Finset (Fin 3)))
      (fun θ ↦ w θ * cov uniqAcc θ L.val) (mem_univ θ₀),
      show cov uniqAcc θ₀ L.val = 0 by simp [cov_uniqAcc, hθ₀], mul_zero, zero_add]
    exact sum_le_sum fun θ _ ↦ mul_le_of_le_one_right (hwp θ).le (cov_le_one _ _ _)
  have hsplit := add_sum_erase (s := (univ : Finset (Fin 3))) w (mem_univ θ₀)
  have hsum_c : ∑ θ : Fin 3, w θ = c := by
    rw [← mul_sum, (infoBoundaryPrior hp0 hp1).sum_toReal_eq_one, mul_one]
  linarith [hwp θ₀]

private lemma sourceFirst_fin3_ind {Z : Type*} [Fintype Z] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (P : Proto (Fin 3) (Fin 3) Z → ℝ → Prop) (h0 : ∀ t, P t 0)
    (hcall : ∀ K g c, 0 < c → P (.call K g) c)
    (hrand : ∀ μ g c, 0 < c → (∀ z, (μ z).toReal ≠ 0 → P (g z) (c * (μ z).toReal)) →
      P (.rand μ g) c) :
    ∀ (t : Proto (Fin 3) (Fin 3) Z) (c : ℝ), 0 ≤ c → t.IsSourceFirst → t.vdepth ≤ 1 →
      (∑ θ : Fin 3, (c * (infoBoundaryPrior hp0 hp1 θ).toReal) *
        t.acc uniqAcc exactVerifier θ = c) → P t c
  | .stop out, c, hc, _, hv, hfull =>
      fin3_targetOnly_eq_zero hp0 hp1 hc (Proto.isTargetOnly_stop out) hv hfull ▸ h0 _
  | .verify y g, c, hc, hsf, hv, hfull =>
      fin3_targetOnly_eq_zero hp0 hp1 hc
        ((Proto.isTargetOnly_verify y g).mpr ((Proto.isSourceFirst_verify y g).mp hsf)) hv hfull ▸
        h0 _
  | .call K g, c, hc, _, _, _ =>
      (eq_or_lt_of_le hc).elim (fun hc0 ↦ hc0 ▸ h0 _) (hcall K g c)
  | .rand μ g, c, hc, hsf, hv, hfull => by
      rcases eq_or_lt_of_le hc with rfl | hcpos
      · exact h0 _
      · simp only [Proto.vdepth_rand] at hv; simp only [Proto.acc_rand] at hfull
        simp_rw [mul_sum] at hfull; rw [sum_comm] at hfull
        have hsum1 : ∑ z : Z, (μ z).toReal *
            (g z).pAcc uniqAcc exactVerifier (infoBoundaryPrior hp0 hp1) = 1 := by
          apply mul_left_cancel₀ hcpos.ne'; rw [mul_one, mul_sum]
          refine (sum_congr rfl fun z _ ↦ ?_).trans hfull
          simp only [Proto.pAcc_def, mul_sum]; exact sum_congr rfl fun θ _ ↦ by ring
        refine hrand μ g c hcpos fun z hz ↦
          sourceFirst_fin3_ind hp0 hp1 P h0 hcall hrand (g z) (c * (μ z).toReal)
            (mul_nonneg hcpos.le ENNReal.toReal_nonneg) (hsf z) (mem_sup_le z hv) ?_
        calc _ = (c * (μ z).toReal) *
                (g z).pAcc uniqAcc exactVerifier (infoBoundaryPrior hp0 hp1) := by
                simp only [Proto.pAcc_def, mul_sum]; exact sum_congr rfl fun θ _ ↦ by ring
          _ = c * (μ z).toReal := by
                rw [pmf_sum_mul_eq_one_imp (fun z' ↦ proto_pAcc_le_one _ _ _ _) hsum1 hz, mul_one]

private def UsesOnlyKernel {Θ Y Z : Type*} (K₀ : DiscreteChannel Θ Z) : Proto Θ Y Z → Prop
  | .stop _ => True | .verify _ g => UsesOnlyKernel K₀ (g true) ∧ UsesOnlyKernel K₀ (g false)
  | .call K g => K = K₀ ∧ ∀ z, UsesOnlyKernel K₀ (g z) | .rand _ g => ∀ z, UsesOnlyKernel K₀ (g z)

private lemma respectsBank_usesOnlyKernel {Θ Y J Z : Type*} {B : FixedBank Θ J Z}
    {K₀ : DiscreteChannel Θ Z} (hB : ∀ tr j, B.kernel tr j = K₀) :
    ∀ {t : FixedProto Θ Y J Z} {tr : List (J × Z)},
      t.RespectsBank B tr → UsesOnlyKernel K₀ t.toProto
  | .stop _, _, _ => trivial
  | .verify _ _, _, ht => ⟨respectsBank_usesOnlyKernel hB ht.1, respectsBank_usesOnlyKernel hB ht.2⟩
  | .call r _ _, tr, ⟨_, hK, hn⟩ =>
      ⟨hK.trans (hB tr r), fun z ↦ respectsBank_usesOnlyKernel hB (hn z)⟩
  | .rand _ _, _, ht => fun z ↦ respectsBank_usesOnlyKernel hB (ht z)

private lemma charge_infoBoundaryKernel_eq (w : Fin 3 → ℝ) :
    charge w infoBoundaryKernel =
      (w 0 + w 1) * Real.logb 2 (1 / pred w infoBoundaryKernel false) +
        w 2 * Real.logb 2 (1 / pred w infoBoundaryKernel true) := by
  rw [charge_def, Fin.sum_univ_three]; simp_rw [Fintype.sum_bool]; simp [infoBoundaryKernel]; ring

private lemma charge_infoBoundaryKernel_zero {w : Fin 3 → ℝ}
    (hsupp : w 2 = 0 ∨ (w 0 = 0 ∧ w 1 = 0)) : charge w infoBoundaryKernel = 0 := by
  rw [charge_infoBoundaryKernel_eq]
  rcases hsupp with hw2 | ⟨hw0, hw1⟩
  · by_cases h01 : w 0 + w 1 = 0 <;>
      simp [pred_def, Fin.sum_univ_three, infoBoundaryKernel, hw2, h01]
  · by_cases h2c : w 2 = 0 <;>
      simp [pred_def, Fin.sum_univ_three, infoBoundaryKernel, hw0, hw1, h2c]

private lemma baux_infoBoundary_zero_of_collapse :
    ∀ {t : Proto (Fin 3) (Fin 3) Bool} {w : Fin 3 → ℝ},
      UsesOnlyKernel infoBoundaryKernel t → (∀ θ, 0 ≤ w θ) →
      (w 2 = 0 ∨ (w 0 = 0 ∧ w 1 = 0)) → t.baux uniqAcc exactVerifier w = 0
  | .stop _, _, _, _, _ => rfl
  | .verify _ g, w, hker, hw, hsupp => by
      simp only [Proto.baux_verify]
      exact sum_eq_zero fun a _ ↦
        baux_infoBoundary_zero_of_collapse (by cases a <;> [exact hker.2; exact hker.1])
          (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
          (hsupp.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr ⟨by simp [h.1], by simp [h.2]⟩)
  | .call _ g, w, ⟨rfl, hker⟩, hw, hsupp => by
      simp only [Proto.baux_call, charge_infoBoundaryKernel_zero hsupp, zero_add]
      exact sum_eq_zero fun z _ ↦ baux_infoBoundary_zero_of_collapse (hker z)
        (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg) (by cases z <;> simp [infoBoundaryKernel])
  | .rand _ g, w, hker, hw, hsupp => by
      simp only [Proto.baux_rand]
      exact sum_eq_zero fun z _ ↦ baux_infoBoundary_zero_of_collapse (hker z)
        (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
        (hsupp.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr ⟨by simp [h.1], by simp [h.2]⟩)

private lemma charge_infoBoundaryPrior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {c : ℝ}
    (hc : 0 < c) :
    charge (fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal) infoBoundaryKernel =
      c * binEntropyBase2 p := by
  have hsum : ∑ θ : Fin 3, c * (infoBoundaryPrior hp0 hp1 θ).toReal = c := by
    rw [← mul_sum, (infoBoundaryPrior hp0 hp1).sum_toReal_eq_one, mul_one]
  have hpt :
      pred (fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal) infoBoundaryKernel true = p := by
    rw [pred_def, hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hc.ne']
    simp [Fin.sum_univ_three, infoBoundaryKernel, hc.ne']
  have hpf : pred (fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal)
      infoBoundaryKernel false = 1 - p := by
    rw [pred_def, hsum, ite_eq_right_iff.mpr fun h ↦ absurd h hc.ne']
    simp only [Fin.sum_univ_three, toReal_infoBoundaryPrior, infoBoundaryKernel, PMF.pure_apply]
    norm_num [show c * (1 - 2 * p) + c * p = c * (1 - p) by ring, hc.ne']
  rw [charge_infoBoundaryKernel_eq, hpt, hpf]
  simp only [toReal_infoBoundaryPrior, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide]
  simp only [binEntropyBase2_eq_logb, Real.logb, one_div, Real.log_inv]; ring

private lemma uniqAcc_fin3_zero :
    uniqAcc (0 : Fin 3) 0 = true ∧ uniqAcc (1 : Fin 3) 0 = false ∧ uniqAcc (2 : Fin 3) 0 = false :=
  ⟨(uniqAcc_eq_true (0 : Fin 3) 0).mpr rfl, Bool.eq_false_iff.mpr (by simp [uniqAcc_eq_true]),
   Bool.eq_false_iff.mpr (by simp [uniqAcc_eq_true])⟩

/-- **Appendix G (`app:fixed`, expected-call and causal-information boundary)**: on `Fin 3` with
prior `(1 - 2p, p, p)` and source `Z = decide (θ = 2)`, an interleaved protocol achieves `1` with
`vdepth ≤ 1`, `qdepth ≤ 1`, `pEcalls = 2 * p`, and `baux = 2 * p`, whereas every zero-error
source-first protocol with `vdepth ≤ 1` uses `pEcalls ≥ 1` and `baux = binEntropyBase2 p > 2 * p`.
-/
theorem fixed_expected_info_boundary {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let q := infoBoundaryPrior hp0 hp1
    (∃ t : FixedProto (Fin 3) (Fin 3) PUnit.{1} Bool,
      t.RespectsBank (infoBoundaryBank PUnit.{1}) [] ∧ t.toProto.vdepth ≤ 1 ∧
      t.toProto.qdepth ≤ 1 ∧ t.toProto.pAcc uniqAcc exactVerifier q = 1 ∧
      t.toProto.pEcalls uniqAcc exactVerifier q = 2 * p ∧
      t.toProto.baux uniqAcc exactVerifier (fun θ ↦ (q θ).toReal) = 2 * p) ∧
    (∀ {Z : Type*} [Fintype Z] (t : Proto (Fin 3) (Fin 3) Z),
      t.IsSourceFirst → t.vdepth ≤ 1 → t.pAcc uniqAcc exactVerifier q = 1 →
      1 ≤ t.pEcalls uniqAcc exactVerifier q) ∧
    (∀ {J : Type*} (t : FixedProto (Fin 3) (Fin 3) J Bool),
      t.RespectsBank (infoBoundaryBank J) [] → t.toProto.IsSourceFirst → t.toProto.vdepth ≤ 1 →
      t.toProto.pAcc uniqAcc exactVerifier q = 1 →
      t.toProto.baux uniqAcc exactVerifier (fun θ ↦ (q θ).toReal) = binEntropyBase2 p ∧
        2 * p < t.toProto.baux uniqAcc exactVerifier (fun θ ↦ (q θ).toReal)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · let t : FixedProto (Fin 3) (Fin 3) PUnit.{1} Bool := .verify 0 fun a ↦
      if a then .stop 0
      else .call PUnit.unit infoBoundaryKernel fun z ↦ if z then .stop 2 else .stop 1
    refine ⟨t, ⟨trivial, ⟨trivial, rfl, fun z ↦ by cases z <;> trivial⟩⟩,
      by simp [t], by simp [t], ?_, ?_, ?_⟩
    · have hacc : ∀ θ : Fin 3, t.toProto.acc uniqAcc exactVerifier θ = 1 := fun θ ↦ by
        fin_cases θ <;> simp [t, infoBoundaryKernel]
      rw [Proto.pAcc_def]; simp_rw [hacc, mul_one]
      exact (infoBoundaryPrior hp0 hp1).sum_toReal_eq_one
    · have ⟨h0, h1, h2f⟩ := uniqAcc_fin3_zero
      simp [Proto.pEcalls_def, Fin.sum_univ_three, t, infoBoundaryKernel, h0, h1, h2f]; ring
    · let w : Fin 3 → ℝ :=
        fun θ ↦ (infoBoundaryPrior hp0 hp1 θ).toReal * (exactVerifier (uniqAcc θ 0) false).toReal
      have ⟨h0, h1, h2f⟩ := uniqAcc_fin3_zero
      have hws : ∑ θ : Fin 3, w θ = 2 * p := by simp [w, Fin.sum_univ_three, h0, h1, h2f]; ring
      have hpred : ∀ b : Bool, pred w infoBoundaryKernel b = 1 / 2 := fun b ↦ by
        rw [pred_def, hws, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
        cases b <;> simp [w, Fin.sum_univ_three, infoBoundaryKernel, h0, h1, h2f] <;> field_simp
      have hpt : pred (fun θ ↦ (infoBoundaryPrior hp0 hp1 θ).toReal *
          (exactVerifier (uniqAcc θ 0) false).toReal) infoBoundaryKernel true = 1 / 2 :=
        hpred true
      have hpf : pred (fun θ ↦ (infoBoundaryPrior hp0 hp1 θ).toReal *
          (exactVerifier (uniqAcc θ 0) false).toReal) infoBoundaryKernel false = 1 / 2 :=
        hpred false
      simp only [t, FixedProto.toProto_verify, Proto.baux_verify, Fintype.sum_bool, ite_true,
        Bool.false_eq_true, ite_false, FixedProto.toProto_stop, Proto.baux_stop, zero_add,
        FixedProto.toProto_call, Proto.baux_call, add_zero,
        charge_infoBoundaryKernel_eq, hpt, hpf]
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
      simp [h0, h1, h2f]; ring
  · intro Z _ t hsf hv hacc
    have hind := sourceFirst_fin3_ind hp0 hp1 (P := fun (t' : Proto (Fin 3) (Fin 3) Z) c ↦
        c ≤ ∑ θ : Fin 3, (c * (infoBoundaryPrior hp0 hp1 θ).toReal) *
          t'.ecalls uniqAcc exactVerifier θ)
      (fun _ ↦ by simp) (fun K g c hc ↦ by
        simp only [Proto.ecalls_call]
        calc c = ∑ θ : Fin 3, (c * (infoBoundaryPrior hp0 hp1 θ).toReal) * 1 := by
                simp_rw [mul_one, ← mul_sum, (infoBoundaryPrior hp0 hp1).sum_toReal_eq_one, mul_one]
          _ ≤ _ := sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right <|
                sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg
                  (proto_ecalls_nonneg uniqAcc exactVerifier _ θ))
                (mul_nonneg hc.le ENNReal.toReal_nonneg))
      (fun μ g c hc ih ↦ by
        simp only [Proto.ecalls_rand]; simp_rw [mul_sum]; rw [sum_comm]
        calc c = ∑ z : Z, c * (μ z).toReal := by rw [← mul_sum, μ.sum_toReal_eq_one, mul_one]
          _ ≤ _ := sum_le_sum fun z _ ↦ by
              by_cases hz : (μ z).toReal = 0
              · simp [hz]
              · exact (ih z hz).trans_eq (sum_congr rfl fun θ _ ↦ by ring))
      t 1 zero_le_one hsf hv (by simpa [Proto.pAcc_def, one_mul] using hacc)
    simpa [Proto.pEcalls_def, one_mul] using hind
  · intro J t htB hsf hv hacc
    have hbaux := sourceFirst_fin3_ind hp0 hp1 (P := fun (t' : Proto (Fin 3) (Fin 3) Bool) c ↦
        UsesOnlyKernel infoBoundaryKernel t' →
        t'.baux uniqAcc exactVerifier (fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal) =
          c * binEntropyBase2 p)
      (fun t' _ ↦ (baux_eq_zero_of_zero uniqAcc exactVerifier t' fun _ ↦ zero_mul _).trans
        (zero_mul _).symm)
      (fun K g c hc hk ↦ by
        obtain ⟨rfl, hker⟩ := hk
        simp only [Proto.baux_call, charge_infoBoundaryPrior hp0 hp1 hc]
        have hz0 : ∀ z : Bool, (g z).baux uniqAcc exactVerifier (fun θ ↦
            c * (infoBoundaryPrior hp0 hp1 θ).toReal * (infoBoundaryKernel θ z).toReal) = 0 :=
          fun z ↦ baux_infoBoundary_zero_of_collapse (hker z)
            (fun _ ↦ mul_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
            (by cases z <;> simp [infoBoundaryKernel])
        simp only [hz0, sum_const_zero, add_zero])
      (fun μ g c hc ih hker ↦ by
        simp only [Proto.baux_rand]
        have hterm : ∀ z : Bool, (g z).baux uniqAcc exactVerifier
            (fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal * (μ z).toReal) =
            c * (μ z).toReal * binEntropyBase2 p := fun z ↦ by
          by_cases hz : (μ z).toReal = 0
          · simp only [hz, mul_zero, zero_mul]; exact baux_eq_zero_of_zero _ _ _ fun _ ↦ rfl
          · rw [show (fun θ ↦ c * (infoBoundaryPrior hp0 hp1 θ).toReal * (μ z).toReal) =
                (fun θ ↦ c * (μ z).toReal * (infoBoundaryPrior hp0 hp1 θ).toReal) by funext θ; ring]
            exact ih z hz (hker z)
        simp_rw [hterm, ← sum_mul, ← mul_sum, μ.sum_toReal_eq_one, mul_one])
      t.toProto 1 zero_le_one hsf hv (by simpa [Proto.pAcc_def, one_mul] using hacc)
      (respectsBank_usesOnlyKernel (fun _ _ ↦ rfl) htB)
    simp only [one_mul] at hbaux; exact ⟨hbaux, hbaux ▸ two_mul_lt_h2 hp0 hp1⟩

end AppendixGBoundaries
end Papers.arxiv_2610_12211
end
