module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Webb, "A Note on Lowness for
   $\Pi^0_1$-Immunity", arXiv:2609.13297 (v1), https://arxiv.org/abs/2609.13297v1. Original paper
   copyright (c) 2026 David J. Webb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Computability.Simple.Hypersimple
public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import PaperLib.Computability.TuringDegree.JumpInversion
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join

import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# $\Pi^0_1$-Immunity, Lowness Equivalence, $\mathrm{Low}(\mathrm{IM})$, and Prefix Sets

This module formalizes the foundational definitions, characterizations, dyadic prefix-set coding,
and $\Delta^0_2$ lowness bound from David J. Webb, *"A Note on Lowness for $\Pi^0_1$-Immunity"*
(`arXiv:2609.13297v1`), under standard Lean axioms:

1. **$\Pi^0_1$-immunity and $\Pi^0_1(A)$-immunity** (`main.tex`, Definition 1):
   Defines `IsPi01Immune` and `IsPi01ImmuneIn`, proves equivalence with co-c.e. supersets, subset
   inheritance, vacuous $\Pi^0_1(A)$-immunity of finite sets, immunity of infinite
   $\Pi^0_1$-immune sets, and oracle anti-monotonicity and Turing congruence.
2. **Lowness for $\Pi^0_1$-immunity** (`main.tex`, Definition 2):
   Defines `IsLowForPi01Immunity` and the class `lowPi01IM`, proves equivalence with quantifying
   solely over infinite $\Pi^0_1$-immune sets, downward closure under Turing reducibility, and
   inclusion of $\Delta^0_1$.
3. **Co-enumeration characterization** (`main.tex`, Lemma 3):
   Defines `pi01BNPi01IM` and proves `lowPi01IM = pi01BNPi01IM` (`lowPi01IM_eq_pi01BNPi01IM`) via
   the exact two-inclusion argument of the paper.
4. **Bijective dyadic string coding and prefix sets** (`main.tex`, proof of Theorem 7):
   Constructs the primitive recursive bijection `equivDyadicNat : List Bool ≃ ℕ` (`toDyadicNat`,
   `ofDyadicNat`) and the prefix set `prefixSet A`, proving Turing recovery from arbitrary
   infinite subsets, immunity for noncomputable `A`, and the $\Delta^0_2$ bound from infinite
   $\Pi^0_1$ subsets.
5. **Lowness for standard immunity and the $\Delta^0_2$ bound** (`main.tex`, Exercise & Addendum):
   Proves `lowIM = {X | IsDelta ∅ 1 (· ∈ X)}` (`lowIM_eq_delta01`) using `prefixSet X`, and proves
   that every `A ∈ lowPi01IM` is $\Delta^0_2$ (`isDelta_two_of_mem_lowPi01IM`).
-/

public section

namespace Papers.arxiv_2609_13297

open scoped Computability
open Encodable Denumerable Function Set TauCeti.ArithmeticalHierarchy
  PaperLib.Computability PaperLib.ArithmeticalHierarchy

/-! ### Internal Oracle-Computability Combinators and Principal Functions -/

private lemma computableIn_find_bool {G : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {b : α × ℕ → Bool} (hb : ComputableIn G b) (hex : ∀ a, ∃ n, b (a, n) = true) :
    ComputableIn G (fun a ↦ Nat.find (hex a)) := by
  classical
  have hnot : ComputableIn G (fun p : α × ℕ ↦ !b p) := Primrec.not.computableIn.comp hb
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some, encode_nat]
    have hrfind : (Nat.rfind fun n ↦ Part.some (decide (encode (!b (a, n)) = 0))) =
        Nat.rfind fun n ↦ Part.some (b (a, n)) := by
      congr 1; funext n; cases b (a, n) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex a)],
      fun hn ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex a) hn)]⟩

private lemma computableIn_find {G : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {p : α × ℕ → Prop} [∀ q, Decidable (p q)] (hp : ComputablePredIn G p)
    (hex : ∀ a, ∃ n, p (a, n)) : ComputableIn G (fun a ↦ Nat.find (hex a)) := by
  obtain ⟨b, hb, hbp⟩ := computablePredIn_iff.mp hp
  have hex' : ∀ a, ∃ n, b (a, n) = true := fun a ↦
    let ⟨n, hn⟩ := hex a; ⟨n, (hbp (a, n)).mp hn⟩
  refine (computableIn_find_bool hb hex').of_eq fun a ↦ congrArg Part.some ?_
  exact Nat.find_congr' (fun {n} ↦ (hbp (a, n)).symm)

private lemma rePredIn_mono_oracle {α : Type*} [Primcodable α] {O₁ O₂ : ℕ →. ℕ} {p : α → Prop}
    (hO : O₁ ≤ᵀ O₂) (hp : REPredIn {O₁} p) : REPredIn {O₂} p :=
  rePredIn_iff.mpr <| (rePredIn_iff.mp hp).subst fun g hg ↦ by
    rw [Set.mem_singleton_iff.mp hg]; exact hO

private lemma rePredIn_empty_oracle_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    REPredIn {(∅ : Set ℕ).oracle} p ↔ REPred p := by
  refine ⟨fun hp ↦ ?_, REPred.rePredIn⟩
  have h := rePredIn_iff.mp hp; rw [Set.oracle_empty] at h; exact h.partrec_of_const

private lemma turingReducible_empty_set_oracle (A : Set ℕ) : (∅ : Set ℕ).oracle ≤ᵀ A.oracle :=
  computablePredIn_singleton_iff_turingReducible_oracle.mp
    (ComputablePred.computablePredIn (Set.computablePred_of_finite Set.finite_empty))

private lemma isPi_one_mono_oracle {A B : Set ℕ} {p : ℕ → Prop}
    (hAB : A.oracle ≤ᵀ B.oracle) (hp : IsPi A 1 p) : IsPi B 1 p := by
  rw [← isSigma_not_iff, isSigma_one_iff] at hp ⊢
  obtain ⟨b, hb, hbp⟩ := hp
  exact ⟨b, hb.mono_oracle hAB, hbp⟩

/-- If an infinite set `X : Set ℕ` is Turing reducible to an oracle `O`, then its principal
function `Nat.nth (· ∈ X)` is computable in `{O}`. -/
theorem computableIn_nth_of_turingReducible {X : Set ℕ} {O : ℕ →. ℕ} (hX : X.Infinite)
    (hXO : X.oracle ≤ᵀ O) : ComputableIn {O} (Nat.nth (· ∈ X)) := by
  classical
  have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
  have hc : ComputablePredIn {O} (· ∈ X) :=
    computablePredIn_singleton_iff_turingReducible_oracle.mpr hXO
  have hEx0 : ∃ m, m ∈ X := hX.nonempty
  have hExStep : ∀ b : ℕ, ∃ m, b < m ∧ m ∈ X := fun b ↦
    let ⟨m, hmX, hbm⟩ := hX.exists_gt b; ⟨m, hbm, hmX⟩
  have hStepPred : ComputablePredIn {O} (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ p.2 ∈ X) :=
    (ComputablePred.computablePredIn Primrec.nat_lt.computablePred).and
      (hc.preimage ComputableIn.snd)
  let step : ℕ → ℕ := fun b ↦ Nat.find (hExStep b)
  have hStepComp : ComputableIn {O} step := computableIn_find hStepPred hExStep
  let g : ℕ → ℕ := fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0) (fun _ ih ↦ step ih) n
  have hgComp : ComputableIn {O} g :=
    ComputableIn.nat_rec (h := fun _ p ↦ step p.2) ComputableIn.id
      (ComputableIn.const (Nat.find hEx0))
      (hStepComp.comp (ComputableIn.snd.comp ComputableIn.snd))
  refine RecursiveIn.of_eq hgComp fun n ↦ congrArg Part.some ?_
  induction n with
  | zero => simpa [g] using (Nat.nth_zero_of_exists (p := (· ∈ X)) hEx0).symm
  | succ n ih =>
    have hspec := Nat.find_spec (hExStep (g n))
    change step (g n) = Nat.nth (· ∈ X) (n + 1)
    apply le_antisymm
    · refine not_lt.1 fun hlt ↦ Nat.find_min (hExStep (g n)) hlt ?_
      exact ⟨ih ▸ (Nat.nth_lt_nth hX').2 (Nat.lt_succ_self n),
        Nat.nth_mem_of_infinite hX' (n + 1)⟩
    · rw [Nat.nth_add_one_le_iff hX' hspec.2, ← ih]; exact hspec.1

/-! ### $\Pi^0_1$-Immunity and $\Pi^0_1(A)$-Immunity -/

/-- A set `X : Set ℕ` is **$\Pi^0_1$-immune** if `X` has no infinite $\Pi^0_1$ subsets. -/
def IsPi01Immune (X : Set ℕ) : Prop :=
  ∀ S : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ S) → S.Infinite → ¬ S ⊆ X
/-- Definitional unfolding of `IsPi01Immune`. -/
theorem isPi01Immune_def (X : Set ℕ) :
    IsPi01Immune X =
      (∀ S : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ S) → S.Infinite → ¬ S ⊆ X) := by
  rfl
/-- Equivalence characterization of `IsPi01Immune`. -/
@[simp, grind =] theorem isPi01Immune_iff {X : Set ℕ} :
    IsPi01Immune X ↔
      ∀ S : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ S) → S.Infinite → ¬ S ⊆ X := by
  rfl

/-- A set `X : Set ℕ` is **$\Pi^0_1(A)$-immune** if `X` has no infinite $\Pi^0_1(A)$ subsets. -/
def IsPi01ImmuneIn (A X : Set ℕ) : Prop :=
  ∀ S : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ S) → S.Infinite → ¬ S ⊆ X
/-- Definitional unfolding of `IsPi01ImmuneIn`. -/
theorem isPi01ImmuneIn_def (A X : Set ℕ) :
    IsPi01ImmuneIn A X =
      (∀ S : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ S) → S.Infinite → ¬ S ⊆ X) := by
  rfl
/-- Equivalence characterization of `IsPi01ImmuneIn`. -/
@[grind =] theorem isPi01ImmuneIn_iff {A X : Set ℕ} :
    IsPi01ImmuneIn A X ↔
      ∀ S : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ S) → S.Infinite → ¬ S ⊆ X := by
  rfl
/-- Relative to `∅`, $\Pi^0_1(\emptyset)$-immunity coincides with $\Pi^0_1$-immunity. -/
@[simp, grind =] theorem isPi01ImmuneIn_empty_iff {X : Set ℕ} :
    IsPi01ImmuneIn ∅ X ↔ IsPi01Immune X := by rfl

/-- A set `S : Set ℕ` is $\Pi^0_1(A)$ if and only if its complement is $A$-c.e. -/
theorem isPi_one_mem_iff_rePredIn_notMem {A S : Set ℕ} :
    TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ S) ↔ REPredIn {A.oracle} (· ∉ S) :=
  isSigma_not_iff.symm.trans
    (isSigma_one_iff_exists_recursiveIn_domain.trans rePredIn_iff_exists_recursiveIn_domain.symm)

/-- A set `S : Set ℕ` is $\Pi^0_1$ if and only if its complement is c.e. -/
theorem isPi_one_empty_mem_iff_rePred_notMem {S : Set ℕ} :
    TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ S) ↔ REPred (· ∉ S) :=
  isSigma_not_iff.symm.trans isSigma_one_empty_iff_rePred

/-- Characterization of `IsPi01Immune` via co-c.e. subsets. -/
theorem isPi01Immune_iff_forall_rePred_notMem {X : Set ℕ} :
    IsPi01Immune X ↔ ∀ S : Set ℕ, REPred (· ∉ S) → S.Infinite → ¬ S ⊆ X := by
  simp only [isPi01Immune_iff, isPi_one_empty_mem_iff_rePred_notMem]

/-- Characterization of `IsPi01ImmuneIn` via $A$-co-c.e. subsets. -/
theorem isPi01ImmuneIn_iff_forall_rePredIn_notMem {A X : Set ℕ} :
    IsPi01ImmuneIn A X ↔ ∀ S : Set ℕ, REPredIn {A.oracle} (· ∉ S) → S.Infinite → ¬ S ⊆ X := by
  simp only [isPi01ImmuneIn_iff, isPi_one_mem_iff_rePredIn_notMem]

/-- Characterization of `IsPi01Immune` via c.e. supersets of `Xᶜ`: every c.e. set `W ⊇ Xᶜ` is
cofinite. -/
theorem isPi01Immune_iff_forall_rePred_subset_compl {X : Set ℕ} :
    IsPi01Immune X ↔ ∀ W : Set ℕ, REPred (· ∈ W) → Xᶜ ⊆ W → Wᶜ.Finite := by
  rw [isPi01Immune_iff_forall_rePred_notMem]
  refine ⟨fun h W hW hXW ↦ Set.not_infinite.mp fun hinf ↦
    h Wᶜ (by simpa using hW) hinf (Set.compl_subset_comm.mp hXW), fun h S hS hSinf hSX ↦
    hSinf (by simpa using h Sᶜ hS (Set.compl_subset_compl.mpr hSX))⟩

/-- Characterization of `IsPi01ImmuneIn` via $A$-c.e. supersets of `Xᶜ`: every $A$-c.e. set
`W ⊇ Xᶜ` is cofinite. -/
theorem isPi01ImmuneIn_iff_forall_rePredIn_subset_compl {A X : Set ℕ} :
    IsPi01ImmuneIn A X ↔ ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → Xᶜ ⊆ W → Wᶜ.Finite := by
  rw [isPi01ImmuneIn_iff_forall_rePredIn_notMem]
  refine ⟨fun h W hW hXW ↦ Set.not_infinite.mp fun hinf ↦
    h Wᶜ (by simpa using hW) hinf (Set.compl_subset_comm.mp hXW), fun h S hS hSinf hSX ↦
    hSinf (by simpa using h Sᶜ hS (Set.compl_subset_compl.mpr hSX))⟩

/-- No infinite $\Pi^0_1(A)$ set is $\Pi^0_1(A)$-immune. -/
theorem not_isPi01ImmuneIn_of_isPi_one_of_infinite {A Y : Set ℕ}
    (hY : TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ Y)) (hinf : Y.Infinite) :
    ¬ IsPi01ImmuneIn A Y :=
  fun h ↦ h Y hY hinf subset_rfl

/-- Subset inheritance for `IsPi01ImmuneIn`: every subset of a $\Pi^0_1(A)$-immune set is
$\Pi^0_1(A)$-immune. -/
theorem IsPi01ImmuneIn.mono {A X Z : Set ℕ} (hZX : Z ⊆ X) (hX : IsPi01ImmuneIn A X) :
    IsPi01ImmuneIn A Z :=
  fun S hS hSinf hSZ ↦ hX S hS hSinf (hSZ.trans hZX)

/-- Subset inheritance for `IsPi01Immune`: every subset of a $\Pi^0_1$-immune set is
$\Pi^0_1$-immune. -/
theorem IsPi01Immune.mono {X Z : Set ℕ} (hZX : Z ⊆ X) (hX : IsPi01Immune X) : IsPi01Immune Z :=
  IsPi01ImmuneIn.mono hZX hX

/-- Every finite set is vacuously $\Pi^0_1(A)$-immune. -/
theorem IsPi01ImmuneIn.of_finite {A X : Set ℕ} (hX : X.Finite) : IsPi01ImmuneIn A X :=
  fun _ _ hSinf hSX ↦ hSinf (hX.subset hSX)

/-- Every finite set is vacuously $\Pi^0_1$-immune. -/
theorem IsPi01Immune.of_finite {X : Set ℕ} (hX : X.Finite) : IsPi01Immune X :=
  IsPi01ImmuneIn.of_finite hX

/-- Every infinite $\Pi^0_1$-immune set is immune in the standard sense (`Set.Immune`), since
every computable set is $\Delta^0_1$ and hence $\Pi^0_1$. -/
theorem IsPi01Immune.immune {X : Set ℕ} (hinf : X.Infinite) (hX : IsPi01Immune X) : X.Immune :=
  Set.immune_iff_forall_computablePred.mpr ⟨hinf, fun C hC hCinf hCX ↦
    hX C (isDelta_iff.mp (isDelta_one_empty_iff_computablePred.mpr hC)).2 hCinf hCX⟩

/-- Oracle anti-monotonicity for `IsPi01ImmuneIn`: if `B ≤ᵀ A` and `X` is $\Pi^0_1(A)$-immune,
then `X` is $\Pi^0_1(B)$-immune. -/
theorem IsPi01ImmuneIn.anti_oracle {A B X : Set ℕ} (hBA : B.oracle ≤ᵀ A.oracle)
    (hX : IsPi01ImmuneIn A X) : IsPi01ImmuneIn B X :=
  fun S hS hSinf ↦ hX S (isPi_one_mono_oracle hBA hS) hSinf

/-- Every $\Pi^0_1(A)$-immune set is $\Pi^0_1$-immune. -/
theorem IsPi01ImmuneIn.isPi01Immune {A X : Set ℕ} (hX : IsPi01ImmuneIn A X) : IsPi01Immune X :=
  hX.anti_oracle (turingReducible_empty_set_oracle A)

/-- Turing-equivalent oracles yield identical notions of $\Pi^0_1(A)$-immunity. -/
theorem isPi01ImmuneIn_congr_oracle {A₁ A₂ X : Set ℕ} (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    IsPi01ImmuneIn A₁ X ↔ IsPi01ImmuneIn A₂ X :=
  ⟨fun h ↦ h.anti_oracle hA.2, fun h ↦ h.anti_oracle hA.1⟩

/-- Relative to any computable oracle `A`, $\Pi^0_1(A)$-immunity coincides with
$\Pi^0_1$-immunity. -/
theorem isPi01ImmuneIn_iff_isPi01Immune_of_computablePred {A X : Set ℕ}
    (hA : ComputablePred (· ∈ A)) : IsPi01ImmuneIn A X ↔ IsPi01Immune X :=
  isPi01ImmuneIn_congr_oracle
    ⟨(A.turingReducible_empty_iff).mpr hA, turingReducible_empty_set_oracle A⟩

/-- `Set.univ` is never $\Pi^0_1(A)$-immune. -/
theorem not_isPi01ImmuneIn_univ (A : Set ℕ) : ¬ IsPi01ImmuneIn A Set.univ := by
  have hfin : (Set.univ : Set ℕ)ᶜ.Finite := by simp
  exact not_isPi01ImmuneIn_of_isPi_one_of_infinite
    (isPi_one_mem_iff_rePredIn_notMem.mpr
      (ComputablePred.computablePredIn (Set.computablePred_of_finite hfin)).rePredIn)
    Set.infinite_univ

/-! ### Lowness for $\Pi^0_1$-Immunity -/

/-- A real `X : Set ℕ` is **low for $\Pi^0_1$-immunity** if every $\Pi^0_1$-immune real `Y` is
also $\Pi^0_1(X)$-immune. -/
def IsLowForPi01Immunity (X : Set ℕ) : Prop :=
  ∀ Y : Set ℕ, IsPi01Immune Y → IsPi01ImmuneIn X Y
/-- Definitional unfolding of `IsLowForPi01Immunity`. -/
theorem isLowForPi01Immunity_def (X : Set ℕ) :
    IsLowForPi01Immunity X = (∀ Y : Set ℕ, IsPi01Immune Y → IsPi01ImmuneIn X Y) := by rfl
/-- Equivalence characterization of `IsLowForPi01Immunity`. -/
@[simp, grind =] theorem isLowForPi01Immunity_iff {X : Set ℕ} :
    IsLowForPi01Immunity X ↔ ∀ Y : Set ℕ, IsPi01Immune Y → IsPi01ImmuneIn X Y := by rfl

/-- The class `lowPi01IM` ($\mathrm{Low}(\Pi^0_1\text{-IM})$) of reals low for
$\Pi^0_1$-immunity. -/
def lowPi01IM : Set (Set ℕ) := {X : Set ℕ | IsLowForPi01Immunity X}
/-- Definitional unfolding of `lowPi01IM`. -/
theorem lowPi01IM_def : lowPi01IM = {X : Set ℕ | IsLowForPi01Immunity X} := by rfl
/-- Membership in `lowPi01IM` unfolds to `IsLowForPi01Immunity`. -/
@[simp, grind =] theorem mem_lowPi01IM_iff {X : Set ℕ} :
    X ∈ lowPi01IM ↔ IsLowForPi01Immunity X := by rfl

/-- Since finite sets are vacuously $\Pi^0_1(X)$-immune, `IsLowForPi01Immunity X` is equivalent to
preserving $\Pi^0_1$-immunity across all infinite $\Pi^0_1$-immune sets `Y`. -/
theorem isLowForPi01Immunity_iff_forall_infinite {X : Set ℕ} :
    IsLowForPi01Immunity X ↔ ∀ Y : Set ℕ, Y.Infinite → IsPi01Immune Y → IsPi01ImmuneIn X Y := by
  refine ⟨fun h Y _ hY ↦ h Y hY, fun h Y hY ↦ ?_⟩
  by_cases hinf : Y.Infinite
  · exact h Y hinf hY
  · exact IsPi01ImmuneIn.of_finite (Set.not_infinite.mp hinf)

/-- Lowness for $\Pi^0_1$-immunity is closed downward under Turing reducibility. -/
theorem IsLowForPi01Immunity.of_turingReducible {A B : Set ℕ} (hBA : B.oracle ≤ᵀ A.oracle)
    (hA : IsLowForPi01Immunity A) : IsLowForPi01Immunity B :=
  fun Y hY ↦ (hA Y hY).anti_oracle hBA

/-- Lowness for $\Pi^0_1$-immunity is invariant under Turing equivalence. -/
theorem isLowForPi01Immunity_congr_oracle {A₁ A₂ : Set ℕ} (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    IsLowForPi01Immunity A₁ ↔ IsLowForPi01Immunity A₂ :=
  ⟨fun h ↦ h.of_turingReducible hA.2, fun h ↦ h.of_turingReducible hA.1⟩

/-- Every computable set is low for $\Pi^0_1$-immunity. -/
theorem computablePred_imp_isLowForPi01Immunity {X : Set ℕ} (hX : ComputablePred (· ∈ X)) :
    IsLowForPi01Immunity X :=
  fun _ hY ↦ (isPi01ImmuneIn_iff_isPi01Immune_of_computablePred hX).mpr hY

/-- The empty set belongs to `lowPi01IM`. -/
theorem empty_mem_lowPi01IM : (∅ : Set ℕ) ∈ lowPi01IM :=
  computablePred_imp_isLowForPi01Immunity (Set.computablePred_of_finite Set.finite_empty)

/-- Immediate inclusion $\Delta^0_1 \subseteq \mathrm{Low}(\Pi^0_1\text{-IM})$. -/
theorem delta01_subset_lowPi01IM :
    {X : Set ℕ | TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ X)} ⊆ lowPi01IM :=
  fun _ hX ↦ computablePred_imp_isLowForPi01Immunity (isDelta_one_empty_iff_computablePred.mp hX)

/-! ### Equivalence with $\Pi^0_1\mathrm{BN}\Pi^0_1\mathrm{IM}$ (`main.tex`, Lemma 3) -/

/-- The class `pi01BNPi01IM` ($\Pi^0_1\mathrm{BN}\Pi^0_1\mathrm{IM}$) of reals `X` that do not
co-enumerate any infinite $\Pi^0_1$-immune real `Y`. -/
def pi01BNPi01IM : Set (Set ℕ) :=
  {X : Set ℕ |
    ¬ ∃ Y : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi X 1 (· ∈ Y) ∧ Y.Infinite ∧ IsPi01Immune Y}
/-- Definitional unfolding of `pi01BNPi01IM`. -/
theorem pi01BNPi01IM_def :
    pi01BNPi01IM =
      {X : Set ℕ | ¬ ∃ Y : Set ℕ,
        TauCeti.ArithmeticalHierarchy.IsPi X 1 (· ∈ Y) ∧ Y.Infinite ∧ IsPi01Immune Y} := by rfl
/-- Membership in `pi01BNPi01IM` holds iff `X` co-enumerates no infinite $\Pi^0_1$-immune set. -/
@[simp, grind =] theorem mem_pi01BNPi01IM_iff {X : Set ℕ} :
    X ∈ pi01BNPi01IM ↔
      ¬ ∃ Y : Set ℕ,
        TauCeti.ArithmeticalHierarchy.IsPi X 1 (· ∈ Y) ∧ Y.Infinite ∧ IsPi01Immune Y := by rfl

/-- Forward inclusion
$\mathrm{Low}(\Pi^0_1\text{-IM}) \subseteq \Pi^0_1\mathrm{BN}\Pi^0_1\mathrm{IM}$: if
`X ∈ lowPi01IM` and `Y` is infinite and $\Pi^0_1(X)$, then `Y` is not $\Pi^0_1(X)$-immune and
therefore by lowness of `X` not $\Pi^0_1$-immune. -/
theorem lowPi01IM_subset_pi01BNPi01IM : lowPi01IM ⊆ pi01BNPi01IM := by
  rintro X hX ⟨Y, hYpi, hYinf, hYimm⟩
  exact not_isPi01ImmuneIn_of_isPi_one_of_infinite hYpi hYinf (hX Y hYimm)

/-- Reverse inclusion
$\Pi^0_1\mathrm{BN}\Pi^0_1\mathrm{IM} \subseteq \mathrm{Low}(\Pi^0_1\text{-IM})$: if
`X ∈ pi01BNPi01IM`, `Y` is $\Pi^0_1$-immune, and `Z ⊆ Y` is $\Pi^0_1(X)$, then `Z` inherits
$\Pi^0_1$-immunity from `Y` and is co-enumerated by `X`, hence must be finite. -/
theorem pi01BNPi01IM_subset_lowPi01IM : pi01BNPi01IM ⊆ lowPi01IM := by
  intro X hX Y hY Z hZpi hZinf hZY
  have hZimm : IsPi01Immune Z := hY.mono hZY
  have hZfin : Z.Finite := Set.not_infinite.mp fun hinf ↦ hX ⟨Z, hZpi, hinf, hZimm⟩
  exact hZinf hZfin

/-- **Characterization of $\mathrm{Low}(\Pi^0_1\text{-IM})$**: a real is low for
$\Pi^0_1$-immunity if and only if it co-enumerates no infinite $\Pi^0_1$-immune real. -/
theorem lowPi01IM_eq_pi01BNPi01IM : lowPi01IM = pi01BNPi01IM :=
  Set.Subset.antisymm lowPi01IM_subset_pi01BNPi01IM pi01BNPi01IM_subset_lowPi01IM

/-- Pointwise equivalence between membership in `lowPi01IM` and `pi01BNPi01IM`. -/
theorem mem_lowPi01IM_iff_mem_pi01BNPi01IM {X : Set ℕ} :
    X ∈ lowPi01IM ↔ X ∈ pi01BNPi01IM := by
  rw [lowPi01IM_eq_pi01BNPi01IM]

/-! ### Bijective Dyadic Coding of Binary Strings and Prefix Sets $S(A)$ -/

/-- Bijective dyadic code of a finite binary string `σ : List Bool`, sending `[]` to `0` and
`b :: σ` to `2 * toDyadicNat σ + (1 + b.toNat)`. -/
def toDyadicNat : List Bool → ℕ
  | [] => 0
  | b :: σ => 2 * toDyadicNat σ + (1 + b.toNat)

/-- Definitional characterization of `toDyadicNat` via `List.foldr`. -/
theorem toDyadicNat_def (σ : List Bool) :
    toDyadicNat σ = σ.foldr (fun b acc ↦ 2 * acc + (1 + b.toNat)) 0 := by
  induction σ with
  | nil => rfl
  | cons b σ ih => simp [toDyadicNat, ih]

/-- The empty binary string has dyadic code `0`. -/
@[simp, grind =] theorem toDyadicNat_nil : toDyadicNat [] = 0 := by rfl
/-- Dyadic code of a non-empty binary string `b :: σ`. -/
@[simp, grind =] theorem toDyadicNat_cons (b : Bool) (σ : List Bool) :
    toDyadicNat (b :: σ) = 2 * toDyadicNat σ + (1 + b.toNat) := by rfl

/-- Inverse dyadic decoder from `ℕ` to `List Bool`, sending `0` to `[]` and `k + 1` to
`decide (k % 2 = 1) :: ofDyadicNat (k / 2)`. -/
def ofDyadicNat : ℕ → List Bool
  | 0 => []
  | k + 1 => decide (k % 2 = 1) :: ofDyadicNat (k / 2)
termination_by k => k
/-- Unfolding characterization of `ofDyadicNat`. -/
theorem ofDyadicNat_def (k : ℕ) :
    ofDyadicNat k =
      if k = 0 then [] else decide ((k - 1) % 2 = 1) :: ofDyadicNat ((k - 1) / 2) := by
  cases k <;> simp [ofDyadicNat]
/-- Code `0` decodes to the empty binary string `[]`. -/
@[simp, grind =] theorem ofDyadicNat_zero : ofDyadicNat 0 = [] := by simp [ofDyadicNat]
/-- Successor unfolding of `ofDyadicNat`. -/
@[simp, grind =] theorem ofDyadicNat_succ (k : ℕ) :
    ofDyadicNat (k + 1) = decide (k % 2 = 1) :: ofDyadicNat (k / 2) := by rw [ofDyadicNat]

/-- `ofDyadicNat` is a left inverse to `toDyadicNat`. -/
@[simp, grind =] theorem ofDyadicNat_toDyadicNat (σ : List Bool) :
    ofDyadicNat (toDyadicNat σ) = σ := by
  induction σ with
  | nil => simp
  | cons b σ ih =>
    have hcode : toDyadicNat (b :: σ) = (2 * toDyadicNat σ + b.toNat) + 1 := by
      simp [toDyadicNat_cons]; omega
    rw [hcode, ofDyadicNat_succ]
    cases b <;> simp [ih, Nat.mul_add_div]

/-- `toDyadicNat` is a right inverse to `ofDyadicNat`. -/
@[simp, grind =] theorem toDyadicNat_ofDyadicNat (k : ℕ) :
    toDyadicNat (ofDyadicNat k) = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [ofDyadicNat_succ, toDyadicNat_cons, ih (m / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega

/-- Bijective equivalence `List Bool ≃ ℕ` given by `toDyadicNat` and `ofDyadicNat`. -/
def equivDyadicNat : List Bool ≃ ℕ where
  toFun := toDyadicNat
  invFun := ofDyadicNat
  left_inv := ofDyadicNat_toDyadicNat
  right_inv := toDyadicNat_ofDyadicNat
/-- Definitional unfolding of `equivDyadicNat`. -/
theorem equivDyadicNat_def :
    equivDyadicNat =
      ⟨toDyadicNat, ofDyadicNat, ofDyadicNat_toDyadicNat, toDyadicNat_ofDyadicNat⟩ := by rfl
/-- Applying `equivDyadicNat` computes `toDyadicNat`. -/
@[simp, grind =] theorem equivDyadicNat_apply (σ : List Bool) :
    equivDyadicNat σ = toDyadicNat σ := by rfl
/-- Applying `equivDyadicNat.symm` computes `ofDyadicNat`. -/
@[simp, grind =] theorem equivDyadicNat_symm_apply (k : ℕ) :
    equivDyadicNat.symm k = ofDyadicNat k := by rfl
/-- `toDyadicNat` is injective. -/
theorem toDyadicNat_injective : Function.Injective toDyadicNat := equivDyadicNat.injective
/-- `ofDyadicNat` is injective. -/
theorem ofDyadicNat_injective : Function.Injective ofDyadicNat := equivDyadicNat.symm.injective
/-- `toDyadicNat` is surjective. -/
theorem toDyadicNat_surjective : Function.Surjective toDyadicNat := equivDyadicNat.surjective
/-- `ofDyadicNat` is surjective. -/
theorem ofDyadicNat_surjective : Function.Surjective ofDyadicNat := equivDyadicNat.symm.surjective

/-- Lower dyadic power bound: `2 ^ σ.length ≤ toDyadicNat σ + 1` for every `σ : List Bool`. -/
theorem two_pow_length_le_toDyadicNat_succ (σ : List Bool) :
    2 ^ σ.length ≤ toDyadicNat σ + 1 := by
  induction σ with
  | nil => simp
  | cons b σ ih => cases b <;> simp [pow_succ'] at ih ⊢ <;> omega

/-- Upper dyadic power bound: `toDyadicNat σ + 1 < 2 ^ (σ.length + 1)` for `σ : List Bool`. -/
theorem toDyadicNat_succ_lt_two_pow_length_succ (σ : List Bool) :
    toDyadicNat σ + 1 < 2 ^ (σ.length + 1) := by
  induction σ with
  | nil => simp
  | cons b σ ih =>
    have hpow : 2 ^ (σ.length + 2) = 2 * 2 ^ (σ.length + 1) := pow_succ' 2 (σ.length + 1)
    cases b <;> simp [hpow] at ih ⊢ <;> omega

/-- Strict length monotonicity: `σ.length < τ.length → toDyadicNat σ < toDyadicNat τ`. -/
theorem toDyadicNat_lt_of_length_lt {σ τ : List Bool} (h : σ.length < τ.length) :
    toDyadicNat σ < toDyadicNat τ := by
  have h1 := toDyadicNat_succ_lt_two_pow_length_succ σ
  have h2 : 2 ^ (σ.length + 1) ≤ 2 ^ τ.length := Nat.pow_le_pow_right (by omega) h
  have h3 := two_pow_length_le_toDyadicNat_succ τ
  omega

/-- The bijective dyadic encoder `toDyadicNat` is primitive recursive. -/
theorem primrec_toDyadicNat : Primrec toDyadicNat := by
  have htoNat : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl
  have hstep : Primrec fun p : List Bool × (Bool × ℕ) ↦ 2 * p.2.2 + (1 + p.2.1.toNat) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.const 1) (htoNat.comp (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun σ ↦
    (toDyadicNat_def σ).symm

private def ofDyadicStep (p : ℕ × List Bool) : ℕ × List Bool :=
  if p.1 = 0 then (0, p.2) else ((p.1 - 1) / 2, decide ((p.1 - 1) % 2 = 1) :: p.2)

private lemma ofDyadicStep_iterate : ∀ (k n : ℕ) (acc : List Bool), k ≤ n →
    ofDyadicStep^[n] (k, acc) = (0, (ofDyadicNat k).reverse ++ acc) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n acc hkn
    cases k with
    | zero =>
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Function.iterate_succ_apply, ofDyadicStep]; simpa using ihn (Nat.zero_le n)
    | succ m =>
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Function.iterate_succ_apply]
      change ofDyadicStep^[n'] ((m / 2), decide (m % 2 = 1) :: acc) = _
      rw [ih (m / 2) (by omega) n' _ (by omega), ofDyadicNat_succ, List.reverse_cons,
        List.append_assoc, List.singleton_append]

/-- The bijective dyadic decoder `ofDyadicNat` is primitive recursive. -/
theorem primrec_ofDyadicNat : Primrec ofDyadicNat := by
  have hstep1 : Primrec ofDyadicStep := by
    have hk : Primrec fun p : ℕ × List Bool ↦ p.1 := Primrec.fst
    have hacc : Primrec fun p : ℕ × List Bool ↦ p.2 := Primrec.snd
    have hm : Primrec fun p : ℕ × List Bool ↦ p.1 - 1 :=
      Primrec.nat_sub.comp hk (Primrec.const 1)
    have hbit : Primrec fun p : ℕ × List Bool ↦ decide ((p.1 - 1) % 2 = 1) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp hm (Primrec.const 2)) (Primrec.const 1)
    exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
      ((Primrec.const 0).pair hacc)
      ((Primrec.nat_div.comp hm (Primrec.const 2)).pair (Primrec.list_cons.comp hbit hacc))
  let iterAux (m n : ℕ) : ℕ × List Bool :=
    Nat.rec (motive := fun _ ↦ ℕ × List Bool) (m, []) (fun _ st ↦ ofDyadicStep st) n
  have hiter_eq : ∀ m n, iterAux m n = ofDyadicStep^[n] (m, []) := fun m n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => change ofDyadicStep (iterAux m n) = _; rw [ih, Function.iterate_succ_apply']
  have hiter : Primrec (fun k ↦ iterAux k k) :=
    Primrec.nat_rec' Primrec.id (Primrec.id.pair (Primrec.const []))
      (hstep1.comp (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_reverse.comp (Primrec.snd.comp hiter)).of_eq fun k ↦ ?_
  rw [hiter_eq k k, ofDyadicStep_iterate k k [] le_rfl]; simp

private lemma extendsOraclePrefix_iff_eq_oraclePrefix {σ : List Bool} {A : Set ℕ} :
    Set.ExtendsOraclePrefix σ A ↔ σ = A.oraclePrefix σ.length := by
  refine ⟨fun h ↦ (h.isPrefix_oraclePrefix le_rfl).eq_of_length (by simp), fun h ↦ ?_⟩
  rw [h]; exact A.extendsOraclePrefix_oraclePrefix σ.length

/-- The **prefix set** (or Dekker set) `prefixSet A` ($S(A) = \{\sigma \in 2^{<\omega} \mid
\sigma \prec A\}$) of `A : Set ℕ`, consisting of all dyadic codes `k : ℕ` whose decoded binary
string `ofDyadicNat k` is an initial prefix of `A`. -/
def prefixSet (A : Set ℕ) : Set ℕ :=
  {k : ℕ | Set.ExtendsOraclePrefix (ofDyadicNat k) A}
/-- Definitional unfolding of `prefixSet`. -/
theorem prefixSet_def (A : Set ℕ) :
    prefixSet A = {k : ℕ | Set.ExtendsOraclePrefix (ofDyadicNat k) A} := by rfl
/-- Membership in `prefixSet A` holds iff `A` extends `ofDyadicNat k`. -/
@[simp, grind =] theorem mem_prefixSet {A : Set ℕ} {k : ℕ} :
    k ∈ prefixSet A ↔ Set.ExtendsOraclePrefix (ofDyadicNat k) A := by rfl

/-- `prefixSet A` is the exact range of `n ↦ toDyadicNat (A.oraclePrefix n)`. -/
theorem prefixSet_eq_range (A : Set ℕ) :
    prefixSet A = Set.range fun n ↦ toDyadicNat (A.oraclePrefix n) := by
  ext k; simp only [mem_prefixSet, extendsOraclePrefix_iff_eq_oraclePrefix, Set.mem_range]
  refine ⟨fun hk ↦ ⟨(ofDyadicNat k).length, by rw [← hk, toDyadicNat_ofDyadicNat]⟩, ?_⟩
  rintro ⟨n, rfl⟩; simp

/-- The prefix-code sequence `n ↦ toDyadicNat (A.oraclePrefix n)` is strictly increasing. -/
theorem strictMono_toDyadicNat_oraclePrefix (A : Set ℕ) :
    StrictMono fun n ↦ toDyadicNat (A.oraclePrefix n) :=
  fun _ _ hmn ↦ toDyadicNat_lt_of_length_lt (by simpa using hmn)

/-- For every set `A : Set ℕ`, its prefix set `prefixSet A` is infinite. -/
theorem infinite_prefixSet (A : Set ℕ) : (prefixSet A).Infinite := by
  rw [prefixSet_eq_range]
  exact Set.infinite_range_of_injective (strictMono_toDyadicNat_oraclePrefix A).injective

/-- For every set `A : Set ℕ`, the complement `(prefixSet A)ᶜ` is infinite. -/
theorem infinite_compl_prefixSet (A : Set ℕ) : (prefixSet A)ᶜ.Infinite := by
  let τ : ℕ → List Bool := fun n ↦ (!A.memBool 0) :: List.replicate n false
  have hτ_mono : StrictMono (fun n ↦ toDyadicNat (τ n)) :=
    fun m n hmn ↦ toDyadicNat_lt_of_length_lt (by simpa [τ] using hmn)
  refine (Set.infinite_range_of_injective hτ_mono.injective).mono ?_
  rintro _ ⟨n, rfl⟩ hmem
  rw [mem_prefixSet, ofDyadicNat_toDyadicNat, Set.extendsOraclePrefix_iff_memBool] at hmem
  have h0 := hmem 0 (by simp [τ]); cases hA0 : A.memBool 0 <;> simp [τ, hA0] at h0

/-- Membership in `prefixSet A` is computable relative to `A.oracle`. -/
theorem computablePredIn_prefixSet (A : Set ℕ) :
    ComputablePredIn {A.oracle} (· ∈ prefixSet A) := by
  have hmb : ComputableIn₂ {A.oracle} (fun (_ : Unit) (z : ℕ) ↦ A.memBool z) :=
    A.computableIn_memBool.comp ComputableIn.snd
  have hpref : ComputableIn {A.oracle} A.oraclePrefix :=
    (hmb.list_range_map.comp ((ComputableIn.const ()).pair ComputableIn.id)).of_eq
      fun n ↦ congrArg Part.some (A.oraclePrefix_def n).symm
  have hdec : ComputableIn {A.oracle} ofDyadicNat := primrec_ofDyadicNat.computableIn
  have htest : ComputableIn {A.oracle}
      (fun k : ℕ ↦ decide (ofDyadicNat k = A.oraclePrefix (ofDyadicNat k).length)) :=
    Primrec.eq.decide.computableIn.comp
      (hdec.pair (hpref.comp (Primrec.list_length.computableIn.comp hdec)))
  refine computablePredIn_iff.mpr ⟨_, htest, fun k ↦ ?_⟩
  rw [mem_prefixSet, extendsOraclePrefix_iff_eq_oraclePrefix, decide_eq_true_eq]

/-- Membership in `prefixSet A` belongs to $\Delta^0_1(A)$. -/
theorem isDelta_one_prefixSet (A : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsDelta A 1 (· ∈ prefixSet A) :=
  isDelta_one_mem_iff_turingReducible.mpr
    (computablePredIn_singleton_iff_turingReducible_oracle.mp (computablePredIn_prefixSet A))

/-- Membership in `prefixSet A` belongs to $\Pi^0_1(A)$. -/
theorem isPi_one_prefixSet (A : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ prefixSet A) :=
  (isDelta_iff.mp (isDelta_one_prefixSet A)).2

/-- `Nat.nth (· ∈ prefixSet A) n` equals `toDyadicNat (A.oraclePrefix n)`. -/
theorem nth_prefixSet (A : Set ℕ) (n : ℕ) :
    Nat.nth (· ∈ prefixSet A) n = toDyadicNat (A.oraclePrefix n) := by
  have h := congrFun (strictMono_toDyadicNat_oraclePrefix A).nth_mem_range n
  rwa [← prefixSet_eq_range] at h

/-- Every `k ∈ prefixSet A` appears at index `(ofDyadicNat k).length` in `Nat.nth`. -/
theorem nth_prefixSet_length_ofDyadicNat {A : Set ℕ} {k : ℕ} (hk : k ∈ prefixSet A) :
    Nat.nth (· ∈ prefixSet A) (ofDyadicNat k).length = k := by
  rw [nth_prefixSet, ← extendsOraclePrefix_iff_eq_oraclePrefix.mp hk, toDyadicNat_ofDyadicNat]

/-- The principal function `Nat.nth (· ∈ prefixSet A)` is computable in `{A.oracle}`. -/
theorem computableIn_nth_prefixSet (A : Set ℕ) :
    ComputableIn {A.oracle} (Nat.nth (· ∈ prefixSet A)) :=
  computableIn_nth_of_turingReducible (infinite_prefixSet A)
    (computablePredIn_singleton_iff_turingReducible_oracle.mp (computablePredIn_prefixSet A))

/-- **Prefix recovery from arbitrary infinite subsets**: for every infinite subset
`Z ⊆ prefixSet A`, `A` is Turing reducible to `Z`. -/
theorem turingReducible_of_subset_prefixSet {A Z : Set ℕ} (hZ : Z ⊆ prefixSet A)
    (hZinf : Z.Infinite) : A.oracle ≤ᵀ Z.oracle := by
  have hfin : ∀ x : ℕ, {k : ℕ | (ofDyadicNat k).length ≤ x}.Finite := fun x ↦ by
    refine (Set.finite_Iio (2 ^ (x + 1))).subset fun k hk ↦ ?_
    have h1 := toDyadicNat_succ_lt_two_pow_length_succ (ofDyadicNat k)
    have h2 : 2 ^ ((ofDyadicNat k).length + 1) ≤ 2 ^ (x + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hk)
    rw [toDyadicNat_ofDyadicNat] at h1; change k < 2 ^ (x + 1); omega
  have hex : ∀ x : ℕ, ∃ k : ℕ,
      (Z.memBool k && decide (x < (ofDyadicNat k).length)) = true := fun x ↦ by
    obtain ⟨k, hkZ, hnotle⟩ := (hZinf.sdiff (hfin x)).nonempty
    change ¬ (ofDyadicNat k).length ≤ x at hnotle; exact ⟨k, by simp [hkZ, not_le.mp hnotle]⟩
  have htest : ComputableIn {Z.oracle}
      (fun p : ℕ × ℕ ↦ Z.memBool p.2 && decide (p.1 < (ofDyadicNat p.2).length)) :=
    Primrec.and.computableIn.comp ((Z.computableIn_memBool.comp ComputableIn.snd).pair
      (Primrec.nat_lt.decide.computableIn.comp (ComputableIn.fst.pair
        ((Primrec.list_length.comp primrec_ofDyadicNat).computableIn.comp ComputableIn.snd))))
  let k₀ : ℕ → ℕ := fun x ↦ Nat.find (hex x)
  have hk₀ : ComputableIn {Z.oracle} k₀ := computableIn_find_bool htest hex
  let decA : ℕ → Bool := fun x ↦ ((ofDyadicNat (k₀ x))[x]?).getD false
  have hdecA : ComputableIn {Z.oracle} decA :=
    Primrec.option_getD.computableIn.comp ((Primrec.list_getElem?.computableIn.comp
      ((primrec_ofDyadicNat.computableIn.comp hk₀).pair ComputableIn.id)).pair
      (ComputableIn.const false))
  refine computablePredIn_singleton_iff_turingReducible_oracle.mp
    (computablePredIn_iff.mpr ⟨decA, hdecA, fun x ↦ ?_⟩)
  have hspec := Bool.and_eq_true_iff.mp (Nat.find_spec (hex x))
  have hxlt : x < (ofDyadicNat (k₀ x)).length := of_decide_eq_true hspec.2
  simp [decA, k₀, List.getElem?_eq_getElem hxlt,
    Set.extendsOraclePrefix_iff.mp (hZ (Set.memBool_eq_true_iff.mp hspec.1)) x hxlt]

/-- Every set `A : Set ℕ` is Turing equivalent to its prefix set `prefixSet A`. -/
theorem turingEquivalent_prefixSet (A : Set ℕ) : (prefixSet A).oracle ≡ᵀ A.oracle :=
  ⟨computablePredIn_singleton_iff_turingReducible_oracle.mp (computablePredIn_prefixSet A),
    turingReducible_of_subset_prefixSet subset_rfl (infinite_prefixSet A)⟩

/-- If `A : Set ℕ` is not computable, then its prefix set `prefixSet A` is immune. -/
theorem immune_prefixSet_of_not_computablePred {A : Set ℕ} (hA : ¬ ComputablePred (· ∈ A)) :
    (prefixSet A).Immune :=
  Set.immune_iff_forall_computablePred.mpr ⟨infinite_prefixSet A, fun C hC hCinf hCA ↦ hA <|
    (A.turingReducible_empty_iff).mp <|
      (turingReducible_of_subset_prefixSet hCA hCinf).trans
        ((C.turingReducible_empty_iff).mpr hC)⟩

/-- If `prefixSet A` contains an infinite $\Pi^0_1$ subset `P`, then `(· ∈ A)` is $\Delta^0_2$. -/
theorem isDelta_two_of_isPi_one_subset_prefixSet {A P : Set ℕ}
    (hP : TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ P)) (hPA : P ⊆ prefixSet A)
    (hPinf : P.Infinite) : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A) := by
  have hPc_red : Pᶜ.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
    (isSigma_one_iff_manyOneReducible_jump.mp (isSigma_not_iff.mpr hP)).turingReducible_oracle
  exact isDelta_two_mem_iff_turingReducible_jump.mpr
    ((turingReducible_of_subset_prefixSet hPA hPinf).trans
      ((Set.turingEquivalent_compl P).2.trans hPc_red))

/-! ### Exercise: $\mathrm{Low}(\mathrm{IM}) = \Delta^0_1$ (`main.tex:61`) -/

/-- Relative immunity: `X : Set ℕ` is **$A$-immune** if `X` is infinite and has no infinite
$A$-c.e. subset. -/
def IsImmuneIn (A X : Set ℕ) : Prop :=
  X.Infinite ∧ ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → W.Infinite → ¬ W ⊆ X
/-- Definitional unfolding of `IsImmuneIn`. -/
theorem isImmuneIn_def (A X : Set ℕ) :
    IsImmuneIn A X =
      (X.Infinite ∧ ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → W.Infinite → ¬ W ⊆ X) := by rfl
/-- Equivalence characterization of `IsImmuneIn`. -/
@[grind =] theorem isImmuneIn_iff {A X : Set ℕ} :
    IsImmuneIn A X ↔
      X.Infinite ∧ ∀ W : Set ℕ, REPredIn {A.oracle} (· ∈ W) → W.Infinite → ¬ W ⊆ X := by rfl
/-- Relative to `∅`, `IsImmuneIn ∅ X` coincides with `Set.Immune X`. -/
@[simp, grind =] theorem isImmuneIn_empty_iff {X : Set ℕ} : IsImmuneIn ∅ X ↔ X.Immune := by
  refine ⟨fun ⟨hinf, hnot⟩ ↦ ⟨hinf, fun W hW ↦ hnot W (REPred.rePredIn hW)⟩,
    fun hX ↦ ⟨hX.infinite, fun W hW ↦ hX.not_subset W (rePredIn_empty_oracle_iff.mp hW)⟩⟩

/-- Oracle anti-monotonicity for `IsImmuneIn`: if `B ≤ᵀ A` and `X` is $A$-immune, then `X` is
$B$-immune. -/
theorem IsImmuneIn.anti_oracle {A B X : Set ℕ} (hBA : B.oracle ≤ᵀ A.oracle)
    (hX : IsImmuneIn A X) : IsImmuneIn B X :=
  ⟨hX.1, fun W hW ↦ hX.2 W (rePredIn_mono_oracle hBA hW)⟩

/-- A real `X : Set ℕ` is **low for immunity** if every immune real `Y` remains $X$-immune. -/
def IsLowForImmunity (X : Set ℕ) : Prop :=
  ∀ Y : Set ℕ, Y.Immune → IsImmuneIn X Y
/-- Definitional unfolding of `IsLowForImmunity`. -/
theorem isLowForImmunity_def (X : Set ℕ) :
    IsLowForImmunity X = (∀ Y : Set ℕ, Y.Immune → IsImmuneIn X Y) := by rfl
/-- Equivalence characterization of `IsLowForImmunity`. -/
@[simp, grind =] theorem isLowForImmunity_iff {X : Set ℕ} :
    IsLowForImmunity X ↔ ∀ Y : Set ℕ, Y.Immune → IsImmuneIn X Y := by rfl

/-- The class `lowIM` ($\mathrm{Low}(\mathrm{IM})$) of reals low for standard immunity. -/
def lowIM : Set (Set ℕ) := {X : Set ℕ | IsLowForImmunity X}
/-- Definitional unfolding of `lowIM`. -/
theorem lowIM_def : lowIM = {X : Set ℕ | IsLowForImmunity X} := by rfl
/-- Membership in `lowIM` unfolds to `IsLowForImmunity`. -/
@[simp, grind =] theorem mem_lowIM_iff {X : Set ℕ} : X ∈ lowIM ↔ IsLowForImmunity X := by rfl

/-- A set `X : Set ℕ` is low for standard immunity if and only if `X` is computable: any
noncomputable `X` computes its infinite prefix set `prefixSet X`, which is immune. -/
theorem isLowForImmunity_iff_computablePred {X : Set ℕ} :
    IsLowForImmunity X ↔ ComputablePred (· ∈ X) := by
  refine ⟨fun hlow ↦ ?_, fun hX Y hY ↦ ?_⟩
  · by_contra hnc
    have himm : (prefixSet X).Immune := immune_prefixSet_of_not_computablePred hnc
    exact (hlow (prefixSet X) himm).2 (prefixSet X) (computablePredIn_prefixSet X).rePredIn
      (infinite_prefixSet X) subset_rfl
  · exact (isImmuneIn_empty_iff.mpr hY).anti_oracle ((X.turingReducible_empty_iff).mpr hX)

/-- **Characterization of $\mathrm{Low}(\mathrm{IM})$**: the class of reals low for standard
immunity equals $\Delta^0_1$. -/
theorem lowIM_eq_delta01 :
    lowIM = {X : Set ℕ | TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ X)} := by
  ext X
  rw [mem_lowIM_iff, isLowForImmunity_iff_computablePred, Set.mem_ofPred_eq,
    isDelta_one_empty_iff_computablePred]

/-! ### Downstream $\Delta^0_2$ Bound for $\mathrm{Low}(\Pi^0_1\text{-IM})$ (`main.tex:131`) -/

/-- Every real `A` that is low for $\Pi^0_1$-immunity is $\Delta^0_2$: since `prefixSet A` is
infinite and $\Pi^0_1(A)$, it is not $\Pi^0_1(A)$-immune, hence by lowness not $\Pi^0_1$-immune,
so `prefixSet A` contains an infinite $\Pi^0_1$ subset `P`, which computes `A` from `∅'`. -/
theorem IsLowForPi01Immunity.isDelta_two {A : Set ℕ} (hA : IsLowForPi01Immunity A) :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A) := by
  have hnotA : ¬ IsPi01ImmuneIn A (prefixSet A) :=
    not_isPi01ImmuneIn_of_isPi_one_of_infinite (isPi_one_prefixSet A) (infinite_prefixSet A)
  have hnot : ¬ IsPi01Immune (prefixSet A) := fun h ↦ hnotA (hA (prefixSet A) h)
  rw [isPi01Immune_iff] at hnot
  push Not at hnot
  obtain ⟨P, hP, hPinf, hPA⟩ := hnot
  exact isDelta_two_of_isPi_one_subset_prefixSet hP hPA hPinf

/-- Membership form of the $\Delta^0_2$ bound: every `A ∈ lowPi01IM` belongs to $\Delta^0_2$. -/
theorem isDelta_two_of_mem_lowPi01IM {A : Set ℕ} (hA : A ∈ lowPi01IM) :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A) :=
  hA.isDelta_two

/-- Every `A ∈ lowPi01IM` is Turing reducible to the halting problem `∅'`. -/
theorem turingReducible_jump_empty_of_mem_lowPi01IM {A : Set ℕ} (hA : A ∈ lowPi01IM) :
    A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
  isDelta_two_mem_iff_turingReducible_jump.mp (isDelta_two_of_mem_lowPi01IM hA)

/-- The second jump `∅''` does not belong to `lowPi01IM`. -/
theorem iterate_jump_two_empty_notMem_lowPi01IM :
    Set.jump^[2] (∅ : Set ℕ) ∉ lowPi01IM :=
  fun h ↦ not_isDelta_succ_mem_iterate_jump (∅ : Set ℕ) 1 (isDelta_two_of_mem_lowPi01IM h)

end Papers.arxiv_2609_13297
