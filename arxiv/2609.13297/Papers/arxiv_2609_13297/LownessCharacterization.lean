module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Webb, "A Note on Lowness for
   $\Pi^0_1$-Immunity", arXiv:2609.13297 (v1), https://arxiv.org/abs/2609.13297v1. Original paper
   copyright (c) 2026 David J. Webb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Computability.Simple.DenseSimple
public import PaperLib.Computability.Simple.MaximalSet
public import PaperLib.Computability.TuringDegree.CEDegree
public import PaperLib.Computability.TuringDegree.MinimalPair
public import Papers.arxiv_2609_13297.Pi01Immunity
public import Papers.arxiv_2609_13297.PrefixCoding
public import TauCeti.Computability.Simple.Post

import PaperLib.Computability.TuringDegree.LimitApproximation
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.TuringDegree.SelfModulus
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# C.E. Degrees from $A$-Maximal Collapse and $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$

This module completes the formalization of David J. Webb, *"A Note on Lowness for
$\Pi^0_1$-Immunity"* (`arXiv:2609.13297v1`), establishing the c.e.-degree collapse theorem for
oracles whose relative maximal sets are all c.e. and proving both the main-text proof and the
shorter Addendum proof of the characterization $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$:

1. **Lachlan's minimal-pair lemmas for maximal and $A$-maximal sets**:
   States `exists_isCEMaximal_isMinimalPair` (`exists_isCEMaximal_forall_computablePred`) and its
   relativization `exists_isMaximalIn_isMinimalPairIn`
   (`exists_isMaximalIn_forall_turingReducible_of_join`) from `PaperLib` theorems for Theorem 2
   of Lachlan (1966).
2. **C.e. Turing degree from c.e.-ness of all $A$-maximal sets**:
   Proves `isSetDegreeGLB_of_isMinimalPairIn_of_turingEquivalent_join`,
   `exists_isMaximalIn_isSetDegreeGLB`, and `isCE_degree_of_forall_isMaximalIn_rePred`
   (`exists_rePred_turingEquivalent_of_forall_isMaximalIn_rePred`) by lifting an $A$-relativized
   maximal minimal pair via prefix-set splicing (`exists_isMaximalIn_turingEquivalent_join`) to a
   minimal pair of $A$-maximal sets *above* $A$ and applying Lemma 18 of Lachlan (1966)
   (`PaperLib.Set.lachlan_isCE_of_rePred_of_isSetDegreeGLB`).
3. **C.e. degree of reals in $\mathrm{Low}(\Pi^0_1\text{-IM})$**:
   Deduces `isCE_degree_of_mem_lowPi01IM` (`exists_rePred_turingEquivalent_of_mem_lowPi01IM`) by
   combining `rePred_of_mem_lowPi01IM_of_isMaximalIn` with
   `isCE_degree_of_forall_isMaximalIn_rePred`.
4. **Co-enumeration of infinite $\Pi^0_1$-immune reals by noncomputable c.e. sets**:
   Proves directly under standard Lean axioms via stage-enumeration moduli that any set `M` dense
   simple (hence any set maximal) relative to a c.e. set `B` computes `B`
   (`turingReducible_of_rePred_of_isDenseSimpleIn`, `turingReducible_of_rePred_of_isMaximalIn`),
   deduces via `exists_isCEMaximal_isMinimalPair` that every noncomputable c.e. set `B`
   co-enumerates an infinite $\Pi^0_1$-immune real
   (`exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred`), and concludes that
   every c.e. set `B ≤ᵀ A` below `A ∈ lowPi01IM` is computable
   (`computablePred_of_mem_lowPi01IM_of_rePred_of_turingReducible`).
5. **Main proof of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$**:
   Proves `lowPi01IM_eq_delta01` (`mem_lowPi01IM_iff_computablePred`) by combining the immediate
   inclusion $\Delta^0_1 \subseteq \mathrm{Low}(\Pi^0_1\text{-IM})$ with c.e.-degree reduction
   (`isCE_degree_of_mem_lowPi01IM`) and computability of c.e. sets below `A`.
6. **Addendum proof of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$**:
   Gives an independent second proof `lowPi01IM_eq_delta01_addendum`
   (`isLowForPi01Immunity_iff_isDelta_one_addendum`) bypassing prefix-set splicing and Lachlan's
   greatest-lower-bound theorem: for `A ∈ lowPi01IM`, the maximal minimal pair `M₀, M₁` remains
   $A$-maximal and hence $A$-dense simple, so both principal functions `Nat.nth (· ∈ Mᵢᶜ)`
   eventually dominate the $\Delta^0_2$ self-modulus `c_A` of `A` (`PaperLib.Set.IsSelfModulus`),
   yielding `A ≤ᵀ Nat.nth (· ∈ Mᵢᶜ) ≤ᵀ Mᵢ` for `i = 0, 1` and hence `A ∈ Δ⁰₁`.
7. **Intended-domain non-vacuity and sanity witnesses**:
   Exhibits an infinite $\Pi^0_1$-immune real (`exists_infinite_isPi01Immune`), verifies
   non-membership of `∅'` and Post's simple set in `lowPi01IM`, membership of `{n | Even n}`, and
   noncomputable intended-domain witnesses for prefix-set maximal coding and maximal minimal pairs
   above `∅'`.

## Axioms and Foundations

All theorems in this module — including those invoking Lachlan's 1966 minimal-pair and
greatest-lower-bound theorems (`PaperLib.Set.lachlan_exists_isMaximalIn_isMinimalPairIn` and
`PaperLib.Set.lachlan_isCE_of_rePred_of_isSetDegreeGLB` from
`PaperLib.Computability.TuringDegree.MinimalPair`) — are proved solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_13297

open scoped Computability
open Encodable Denumerable Filter Function Set TauCeti.ArithmeticalHierarchy
  PaperLib.Computability PaperLib.ArithmeticalHierarchy PaperLib.Approximation

/-! ### Internal Oracle-Computability Helpers -/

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

private lemma isPi_one_mono_oracle {A B : Set ℕ} {p : ℕ → Prop}
    (hAB : A.oracle ≤ᵀ B.oracle) (hp : TauCeti.ArithmeticalHierarchy.IsPi A 1 p) :
    TauCeti.ArithmeticalHierarchy.IsPi B 1 p := by
  rw [← isSigma_not_iff, isSigma_one_iff] at hp ⊢
  obtain ⟨b, hb, hbp⟩ := hp
  exact ⟨b, hb.mono_oracle hAB, hbp⟩

/-! ### Lachlan's Maximal Minimal-Pair Lemmas (`\label{LachlanA}` and `\label{L1966a}`) -/

/-- **Lachlan's Maximal Minimal-Pair Lemma**: there exist maximal c.e. sets `M, N : Set ℕ`
forming a minimal pair (`PaperLib.Set.IsMinimalPair M N`). -/
theorem exists_isCEMaximal_isMinimalPair :
    ∃ M N : Set ℕ, M.IsCEMaximal ∧ N.IsCEMaximal ∧ PaperLib.Set.IsMinimalPair M N :=
  PaperLib.Set.lachlan_exists_isCEMaximal_isMinimalPair

/-- Unfolded Turing-reducibility form of Lachlan's maximal minimal-pair lemma: there exist
maximal c.e. sets `M, N` such that every set `B` reducible to both `M` and `N` is computable. -/
theorem exists_isCEMaximal_forall_computablePred :
    ∃ M N : Set ℕ, M.IsCEMaximal ∧ N.IsCEMaximal ∧
      ∀ B : Set ℕ, B.oracle ≤ᵀ M.oracle → B.oracle ≤ᵀ N.oracle → ComputablePred (· ∈ B) := by
  obtain ⟨M, N, hM, hN, hmp⟩ := exists_isCEMaximal_isMinimalPair
  exact ⟨M, N, hM, hN, fun _ hBM hBN ↦ hmp.computablePred_of_turingReducible hBM hBN⟩

/-- **Relativized Lachlan Maximal Minimal-Pair Lemma**: for every oracle `A : Set ℕ`, there exist
$A$-maximal sets `M, N : Set ℕ` forming a minimal pair relative to `A`
(`PaperLib.Set.IsMinimalPairIn A M N`). -/
theorem exists_isMaximalIn_isMinimalPairIn (A : Set ℕ) :
    ∃ M N : Set ℕ, M.IsMaximalIn A ∧ N.IsMaximalIn A ∧ PaperLib.Set.IsMinimalPairIn A M N :=
  PaperLib.Set.lachlan_exists_isMaximalIn_isMinimalPairIn A

/-- Unfolded join-reducibility form of the relativized Lachlan maximal minimal-pair lemma: for
every real `A`, there exist $A$-maximal sets `M, N` such that whenever `B ≤ᵀ M ⊕ A` and
`B ≤ᵀ N ⊕ A`, we have `B ≤ᵀ A`. -/
theorem exists_isMaximalIn_forall_turingReducible_of_join (A : Set ℕ) :
    ∃ M N : Set ℕ, M.IsMaximalIn A ∧ N.IsMaximalIn A ∧
      ∀ B : Set ℕ, B.oracle ≤ᵀ (M.join A).oracle → B.oracle ≤ᵀ (N.join A).oracle →
        B.oracle ≤ᵀ A.oracle := by
  obtain ⟨M, N, hM, hN, hmp⟩ := exists_isMaximalIn_isMinimalPairIn A
  exact ⟨M, N, hM, hN, fun _ hBM hBN ↦ hmp.turingReducible_of_join hBM hBN⟩

/-! ### C.E. Degree from C.E.-ness of All $A$-Maximal Sets -/

/-- Lifting a minimal pair relative to `A` to a minimal pair *above* `A`: if `(M, N)` is a minimal
pair relative to `A` and `M₁ ≡ᵀ M ⊕ A`, `N₁ ≡ᵀ N ⊕ A`, then `A` is the greatest lower bound of
`M₁` and `N₁` among set Turing degrees (`PaperLib.Set.IsSetDegreeGLB M₁ N₁ A`). -/
theorem isSetDegreeGLB_of_isMinimalPairIn_of_turingEquivalent_join {A M N M₁ N₁ : Set ℕ}
    (hmp : PaperLib.Set.IsMinimalPairIn A M N)
    (hM₁ : M₁.oracle ≡ᵀ (M.join A).oracle)
    (hN₁ : N₁.oracle ≡ᵀ (N.join A).oracle) :
    PaperLib.Set.IsSetDegreeGLB M₁ N₁ A :=
  PaperLib.Set.isSetDegreeGLB_iff.mpr
    ⟨Set.turingReducible_join_right.trans hM₁.2,
      Set.turingReducible_join_right.trans hN₁.2,
      fun _ hBM₁ hBN₁ ↦ hmp.turingReducible_of_join (hBM₁.trans hM₁.1) (hBN₁.trans hN₁.1)⟩

/-- Combining the relativized Lachlan minimal-pair lemma with prefix-set maximal coding produces,
for every oracle `A`, a pair of $A$-maximal sets `M₁, N₁` strictly above `A` whose set-degree
greatest lower bound is `A`. -/
theorem exists_isMaximalIn_isSetDegreeGLB (A : Set ℕ) :
    ∃ M₁ N₁ : Set ℕ, M₁.IsMaximalIn A ∧ N₁.IsMaximalIn A ∧
      ¬ (M₁.oracle ≤ᵀ A.oracle) ∧ ¬ (N₁.oracle ≤ᵀ A.oracle) ∧
      PaperLib.Set.IsSetDegreeGLB M₁ N₁ A := by
  obtain ⟨M, N, hM, hN, hmp⟩ := exists_isMaximalIn_isMinimalPairIn A
  obtain ⟨M₁, hM₁_max, hM₁_eq⟩ := exists_isMaximalIn_turingEquivalent_join hM
  obtain ⟨N₁, hN₁_max, hN₁_eq⟩ := exists_isMaximalIn_turingEquivalent_join hN
  exact ⟨M₁, N₁, hM₁_max, hN₁_max, hM₁_max.not_turingReducible, hN₁_max.not_turingReducible,
    isSetDegreeGLB_of_isMinimalPairIn_of_turingEquivalent_join hmp hM₁_eq hN₁_eq⟩

/-- **C.E. Degree from C.E.-ness of All $A$-Maximal Sets**: if every $A$-maximal set is
computably enumerable, then `A` has c.e. Turing degree (`(TuringDegree.ofSet A).IsCE`). -/
theorem isCE_degree_of_forall_isMaximalIn_rePred {A : Set ℕ}
    (hA : ∀ M : Set ℕ, M.IsMaximalIn A → REPred (· ∈ M)) :
    (TuringDegree.ofSet A).IsCE := by
  obtain ⟨M, N, hM, hN, hmp⟩ := exists_isMaximalIn_isMinimalPairIn A
  obtain ⟨M₁, hM₁_max, hM₁_eq⟩ := exists_isMaximalIn_turingEquivalent_join hM
  obtain ⟨N₁, hN₁_max, hN₁_eq⟩ := exists_isMaximalIn_turingEquivalent_join hN
  have hglb : PaperLib.Set.IsSetDegreeGLB M₁ N₁ A :=
    isSetDegreeGLB_of_isMinimalPairIn_of_turingEquivalent_join hmp hM₁_eq hN₁_eq
  exact PaperLib.Set.lachlan_isCE_of_rePred_of_isSetDegreeGLB
    (hA M₁ hM₁_max) (hA N₁ hN₁_max) hglb

/-- Explicit c.e.-witness form of `isCE_degree_of_forall_isMaximalIn_rePred`: if every $A$-maximal
set is c.e., then `A` is Turing equivalent to some c.e. set `W`. -/
theorem exists_rePred_turingEquivalent_of_forall_isMaximalIn_rePred {A : Set ℕ}
    (hA : ∀ M : Set ℕ, M.IsMaximalIn A → REPred (· ∈ M)) :
    ∃ W : Set ℕ, REPred (· ∈ W) ∧ A.oracle ≡ᵀ W.oracle := by
  obtain ⟨W, hW, hdeg⟩ :=
    TuringDegree.isCE_iff.mp (isCE_degree_of_forall_isMaximalIn_rePred hA)
  exact ⟨W, hW, (TuringDegree.ofSet_eq_ofSet_iff.mp hdeg).symm⟩

/-! ### C.E. Degree of Reals in $\mathrm{Low}(\Pi^0_1\text{-IM})$ -/

/-- **C.E. Degree Corollary for $\mathrm{Low}(\Pi^0_1\text{-IM})$**: if `A ∈ lowPi01IM`, then `A`
has c.e. Turing degree. -/
theorem isCE_degree_of_mem_lowPi01IM {A : Set ℕ} (hA : A ∈ lowPi01IM) :
    (TuringDegree.ofSet A).IsCE :=
  isCE_degree_of_forall_isMaximalIn_rePred fun _ hM ↦
    rePred_of_mem_lowPi01IM_of_isMaximalIn hA hM

/-- Predicate form of `isCE_degree_of_mem_lowPi01IM`. -/
theorem IsLowForPi01Immunity.isCE_degree {A : Set ℕ} (hA : IsLowForPi01Immunity A) :
    (TuringDegree.ofSet A).IsCE :=
  isCE_degree_of_mem_lowPi01IM (mem_lowPi01IM_iff.mpr hA)

/-- Explicit c.e.-witness form of `isCE_degree_of_mem_lowPi01IM`: every `A ∈ lowPi01IM` is Turing
equivalent to some c.e. set `B`. -/
theorem exists_rePred_turingEquivalent_of_mem_lowPi01IM {A : Set ℕ} (hA : A ∈ lowPi01IM) :
    ∃ B : Set ℕ, REPred (· ∈ B) ∧ A.oracle ≡ᵀ B.oracle :=
  exists_rePred_turingEquivalent_of_forall_isMaximalIn_rePred fun _ hM ↦
    rePred_of_mem_lowPi01IM_of_isMaximalIn hA hM

/-! ### Noncomputable C.E. Co-Enumeration of Infinite $\Pi^0_1$-Immune Reals -/

/-- Elementary c.e. stage-modulus domination lemma: if `B` is c.e. and `M` is $B$-dense simple
(`M.IsDenseSimpleIn B`), then `B ≤ᵀ M`. Indeed, `B` computes its least stage-entry modulus `m_B`
along a monotone computable stage enumeration `BStage`, and `Nat.nth (· ∈ Mᶜ) ≤ᵀ M` eventually
dominates `m_B`, determining `x ∈ B` via `x ∈ BStage (Nat.nth (· ∈ Mᶜ) x)` for all large `x`. -/
theorem turingReducible_of_rePred_of_isDenseSimpleIn {B M : Set ℕ}
    (hB : REPred (· ∈ B)) (hM : M.IsDenseSimpleIn B) : B.oracle ≤ᵀ M.oracle := by
  obtain ⟨BStage, hmono, -, hcode, hlim⟩ := TauCeti.Enumeration.rePred_iff_exists_stages.mp hB
  have hmemStage : ComputablePred (fun p : ℕ × ℕ ↦ p.2 ∈ BStage p.1) :=
    TauCeti.Enumeration.computablePred_mem_of_computable_equivBitIndices hcode
  let bStage : ℕ × ℕ → Bool := fun p ↦ decide (p.2 ∈ BStage p.1)
  have hbStage : Computable bStage := computablePred_iff_computable_decide.mp hmemStage
  have hmemB : ∀ x : ℕ, x ∈ B ↔ ∃ s, x ∈ BStage s := fun x ↦ by
    have hlim_x : x ∈ TauCeti.Enumeration.stageLimit BStage ↔ x ∈ B := by
      rw [hlim]; rfl
    exact hlim_x.symm.trans TauCeti.Enumeration.mem_stageLimit
  have hstab : ∀ (x s₀ s : ℕ), (B.memBool x == bStage (s₀, x)) = true → s₀ ≤ s →
      (bStage (s, x) = true ↔ x ∈ B) := by
    intro x s₀ s hs₀ hle
    have heq : B.memBool x = bStage (s₀, x) := beq_iff_eq.mp hs₀
    by_cases hxB : x ∈ B
    · have hb₀ : bStage (s₀, x) = true := by rwa [← heq, Set.memBool_eq_true_iff]
      have hx₀ : x ∈ BStage s₀ := of_decide_eq_true hb₀
      exact ⟨fun _ ↦ hxB, fun _ ↦ decide_eq_true (hmono hle hx₀)⟩
    · have hxNot : ∀ t, x ∉ BStage t := fun t hxt ↦ hxB ((hmemB x).mpr ⟨t, hxt⟩)
      exact ⟨fun hbs ↦ False.elim (hxNot s (of_decide_eq_true hbs)),
        fun hx ↦ False.elim (hxB hx)⟩
  have hex : ∀ x : ℕ, ∃ s : ℕ, (B.memBool x == bStage (s, x)) = true := fun x ↦ by
    by_cases hxB : x ∈ B
    · obtain ⟨s, hxs⟩ := (hmemB x).mp hxB
      exact ⟨s, beq_iff_eq.mpr
        ((Set.memBool_eq_true_iff.mpr hxB).trans (decide_eq_true hxs).symm)⟩
    · refine ⟨0, beq_iff_eq.mpr ?_⟩
      have h0 : x ∉ BStage 0 := fun hx0 ↦ hxB ((hmemB x).mpr ⟨0, hx0⟩)
      change B.memBool x = decide (x ∈ BStage 0)
      rw [Bool.eq_false_iff.mpr (mt Set.memBool_eq_true_iff.mp hxB), decide_eq_false h0]
  have hq : ComputableIn {B.oracle} (fun p : ℕ × ℕ ↦ B.memBool p.1 == bStage (p.2, p.1)) :=
    Primrec.beq.computableIn.comp
      ((B.computableIn_memBool.comp ComputableIn.fst).pair
        (hbStage.computableIn.comp (ComputableIn.snd.pair ComputableIn.fst)))
  let mB : ℕ → ℕ := fun x ↦ Nat.find (hex x)
  have hmB : ComputableIn {B.oracle} mB := computableIn_find_bool hq hex
  have hdom : mB ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ) := hM.eventually_le_nth_compl hmB
  have hpMc : ComputableIn {M.oracle} (Nat.nth (· ∈ Mᶜ)) :=
    computableIn_nth_of_turingReducible hM.infinite_compl (Set.turingReducible_compl M)
  let approx : ℕ → ℕ := fun x ↦ cond (bStage (Nat.nth (· ∈ Mᶜ) x, x)) 1 0
  have happrox : ComputableIn {M.oracle} approx :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      (hbStage.computableIn.comp (hpMc.pair ComputableIn.id))
  have hev : approx =ᶠ[Filter.atTop] B.indicator (1 : ℕ → ℕ) := by
    filter_upwards [hdom] with x hx
    have hiff := hstab x (mB x) (Nat.nth (· ∈ Mᶜ) x) (Nat.find_spec (hex x)) hx
    dsimp only [approx]
    cases hval : bStage (Nat.nth (· ∈ Mᶜ) x, x)
    · have hnotB : x ∉ B := fun hxB ↦ Bool.false_ne_true (hval.symm.trans (hiff.mpr hxB))
      simp [Set.indicator_of_notMem hnotB]
    · simp [Set.indicator_of_mem (hiff.mp hval)]
  exact (B.turingReducible_iff_computableIn_indicator M.oracle).mpr
    (computableIn_of_eventuallyEq happrox hev)

/-- By Martin's dense-simplicity theorem for relativized maximal sets, if `B` is c.e. and `M` is
$B$-maximal, then `B ≤ᵀ M`. -/
theorem turingReducible_of_rePred_of_isMaximalIn {B M : Set ℕ}
    (hB : REPred (· ∈ B)) (hM : M.IsMaximalIn B) : B.oracle ≤ᵀ M.oracle :=
  turingReducible_of_rePred_of_isDenseSimpleIn hB hM.isDenseSimpleIn

/-- Splitting a maximal set's complement relative to `B`: if `M` is c.e. maximal (`M.IsCEMaximal`)
but fails to remain $B$-maximal (`¬ M.IsMaximalIn B`), then `B` co-enumerates an infinite
$\Pi^0_1$-immune subset `Y ⊆ Mᶜ`. -/
theorem exists_infinite_isPi_one_isPi01Immune_of_isCEMaximal_of_not_isMaximalIn {B M : Set ℕ}
    (hM : M.IsCEMaximal) (hnot : ¬ M.IsMaximalIn B) :
    ∃ Y : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi B 1 (· ∈ Y) ∧
      Y.Infinite ∧ Y ⊆ Mᶜ ∧ IsPi01Immune Y := by
  have hsplit : ∃ E : Set ℕ,
      REPredIn {B.oracle} (· ∈ E) ∧ M ⊆ E ∧ (E \ M).Infinite ∧ Eᶜ.Infinite := by
    by_contra hno
    apply hnot
    refine Set.isMaximalIn_iff.mpr ⟨REPred.rePredIn hM.rePred, hM.infinite_compl, fun E hE hME ↦ ?_⟩
    by_cases hEM : (E \ M).Finite
    · exact Or.inl hEM
    · refine Or.inr (Set.not_infinite.mp fun hEc ↦ ?_)
      exact hno ⟨E, hE, hME, Set.not_finite.mp hEM, hEc⟩
  obtain ⟨E, hE, hME, hEM_inf, hEc_inf⟩ := hsplit
  refine ⟨Eᶜ, isPi_one_mem_iff_rePredIn_notMem.mpr (hE.of_eq fun x ↦ by simp),
    hEc_inf, Set.compl_subset_compl.mpr hME, isPi01Immune_iff.mpr fun P hP hPinf hPEc ↦ ?_⟩
  let W : Set ℕ := Pᶜ
  have hW_re : REPred (· ∈ W) := isPi_one_empty_mem_iff_rePred_notMem.mp hP
  have hEW : E ⊆ W := fun _ hxE hxP ↦ hPEc hxP hxE
  rcases hM.finite_sdiff_or_finite_compl hW_re (hME.trans hEW) with hWM_fin | hWc_fin
  · exact hEM_inf (hWM_fin.subset (Set.sdiff_subset_sdiff hEW subset_rfl))
  · exact hPinf (by simpa [W] using hWc_fin)

/-- Every noncomputable c.e. set `B` co-enumerates an infinite $\Pi^0_1$-immune real `Y`. -/
theorem exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred {B : Set ℕ}
    (hB : REPred (· ∈ B)) (hnc : ¬ ComputablePred (· ∈ B)) :
    ∃ Y : Set ℕ,
      TauCeti.ArithmeticalHierarchy.IsPi B 1 (· ∈ Y) ∧ Y.Infinite ∧ IsPi01Immune Y := by
  obtain ⟨M₀, M₁, hM₀, hM₁, hmp⟩ := exists_isCEMaximal_isMinimalPair
  have hnotBoth : ¬ (B.oracle ≤ᵀ M₀.oracle ∧ B.oracle ≤ᵀ M₁.oracle) :=
    fun ⟨h₀, h₁⟩ ↦ hnc (hmp.computablePred_of_turingReducible h₀ h₁)
  by_cases hBM₀ : B.oracle ≤ᵀ M₀.oracle
  · have hnotM₁ : ¬ M₁.IsMaximalIn B :=
      fun hmax ↦ hnotBoth ⟨hBM₀, turingReducible_of_rePred_of_isMaximalIn hB hmax⟩
    obtain ⟨Y, hYpi, hYinf, -, hYimm⟩ :=
      exists_infinite_isPi_one_isPi01Immune_of_isCEMaximal_of_not_isMaximalIn hM₁ hnotM₁
    exact ⟨Y, hYpi, hYinf, hYimm⟩
  · have hnotM₀ : ¬ M₀.IsMaximalIn B :=
      mt (turingReducible_of_rePred_of_isMaximalIn hB) hBM₀
    obtain ⟨Y, hYpi, hYinf, -, hYimm⟩ :=
      exists_infinite_isPi_one_isPi01Immune_of_isCEMaximal_of_not_isMaximalIn hM₀ hnotM₀
    exact ⟨Y, hYpi, hYinf, hYimm⟩

/-- Consequently, no noncomputable c.e. set `B` belongs to `pi01BNPi01IM`. -/
theorem not_mem_pi01BNPi01IM_of_rePred_not_computablePred {B : Set ℕ}
    (hB : REPred (· ∈ B)) (hnc : ¬ ComputablePred (· ∈ B)) : B ∉ pi01BNPi01IM :=
  fun h ↦ (mem_pi01BNPi01IM_iff.mp h)
    (exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred hB hnc)

/-- If `A ∈ lowPi01IM`, then every c.e. set `B` Turing reducible to `A` is computable: otherwise
`B` would co-enumerate an infinite $\Pi^0_1$-immune real `Y`, so `A` would also co-enumerate `Y`,
contradicting `lowPi01IM = pi01BNPi01IM`. -/
theorem computablePred_of_mem_lowPi01IM_of_rePred_of_turingReducible {A B : Set ℕ}
    (hA : A ∈ lowPi01IM) (hB : REPred (· ∈ B)) (hBA : B.oracle ≤ᵀ A.oracle) :
    ComputablePred (· ∈ B) := by
  by_contra hnc
  obtain ⟨Y, hYpiB, hYinf, hYimm⟩ :=
    exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred hB hnc
  have hYpiA : TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ Y) := isPi_one_mono_oracle hBA hYpiB
  exact (mem_pi01BNPi01IM_iff.mp (mem_lowPi01IM_iff_mem_pi01BNPi01IM.mp hA))
    ⟨Y, hYpiA, hYinf, hYimm⟩

/-! ### Main Proof of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$ -/

/-- Forward inclusion $\mathrm{Low}(\Pi^0_1\text{-IM}) \subseteq \Delta^0_1$ via c.e.-degree
collapse (`isCE_degree_of_mem_lowPi01IM`) and computability of c.e. sets below `A`. -/
theorem lowPi01IM_subset_delta01 :
    lowPi01IM ⊆ {A : Set ℕ | TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ A)} := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := exists_rePred_turingEquivalent_of_mem_lowPi01IM hA
  have hBcomp : ComputablePred (· ∈ B) :=
    computablePred_of_mem_lowPi01IM_of_rePred_of_turingReducible hA hB hAB.2
  have hAcomp : ComputablePred (· ∈ A) :=
    (A.turingReducible_empty_iff).mp (hAB.1.trans ((B.turingReducible_empty_iff).mpr hBcomp))
  exact isDelta_one_empty_iff_computablePred.mpr hAcomp

/-- **Main Characterization Theorem ($\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$)**: the class
of reals low for $\Pi^0_1$-immunity equals $\Delta^0_1$. -/
theorem lowPi01IM_eq_delta01 :
    lowPi01IM = {A : Set ℕ | TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ A)} :=
  Set.Subset.antisymm lowPi01IM_subset_delta01 delta01_subset_lowPi01IM

/-- Membership in `lowPi01IM` holds iff `A` is computable (`ComputablePred (· ∈ A)`). -/
theorem mem_lowPi01IM_iff_computablePred {A : Set ℕ} :
    A ∈ lowPi01IM ↔ ComputablePred (· ∈ A) := by
  rw [lowPi01IM_eq_delta01, Set.mem_ofPred_eq, isDelta_one_empty_iff_computablePred]

/-- Predicate form: `IsLowForPi01Immunity A` holds if and only if `A` is computable. -/
theorem isLowForPi01Immunity_iff_computablePred {A : Set ℕ} :
    IsLowForPi01Immunity A ↔ ComputablePred (· ∈ A) :=
  mem_lowPi01IM_iff.symm.trans mem_lowPi01IM_iff_computablePred

/-- Hierarchy predicate form: `IsLowForPi01Immunity A` holds if and only if `(· ∈ A)` is
$\Delta^0_1$. -/
theorem isLowForPi01Immunity_iff_isDelta_one {A : Set ℕ} :
    IsLowForPi01Immunity A ↔ TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ A) :=
  isLowForPi01Immunity_iff_computablePred.trans isDelta_one_empty_iff_computablePred.symm

/-! ### Addendum Proof of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$ via Self-Moduli -/

/-- **Addendum Characterization Theorem ($\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$, shorter
self-modulus proof)**: fixes `A ∈ lowPi01IM`, takes the unrelativized maximal minimal pair
`M₀, M₁` from `exists_isCEMaximal_isMinimalPair`, observes that both remain $A$-maximal and hence
$A$-dense simple, obtains a $\Delta^0_2$ self-modulus `c_A` for `A` via Soare's Computation
Function Theorem (`Set.exists_isSelfModulus_of_isDelta_two`), and deduces
`A ≤ᵀ Nat.nth (· ∈ Mᵢᶜ) ≤ᵀ Mᵢ` for `i = 0, 1`, whence `A` is computable by minimal-pair
domination. -/
theorem isLowForPi01Immunity_iff_isDelta_one_addendum {A : Set ℕ} :
    IsLowForPi01Immunity A ↔ TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ A) := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ mem_lowPi01IM_iff.mp (delta01_subset_lowPi01IM hA)⟩
  have hAmem : A ∈ lowPi01IM := mem_lowPi01IM_iff.mpr hA
  obtain ⟨M₀, M₁, hM₀, hM₁, hmp⟩ := exists_isCEMaximal_isMinimalPair
  have hM₀A : M₀.IsMaximalIn A := isMaximalIn_of_mem_lowPi01IM_of_isCEMaximal hAmem hM₀
  have hM₁A : M₁.IsMaximalIn A := isMaximalIn_of_mem_lowPi01IM_of_isCEMaximal hAmem hM₁
  have hd₀ : M₀.IsDenseSimpleIn A := hM₀A.isDenseSimpleIn
  have hd₁ : M₁.IsDenseSimpleIn A := hM₁A.isDenseSimpleIn
  obtain ⟨cA, hcA⟩ :=
    PaperLib.Set.exists_isSelfModulus_of_isDelta_two (isDelta_two_of_mem_lowPi01IM hAmem)
  have hdom₀ : cA ≤ᶠ[Filter.atTop] Nat.nth (· ∈ M₀ᶜ) :=
    hd₀.eventually_le_nth_compl hcA.computableIn
  have hdom₁ : cA ≤ᶠ[Filter.atTop] Nat.nth (· ∈ M₁ᶜ) :=
    hd₁.eventually_le_nth_compl hcA.computableIn
  have hA_M₀ : A.oracle ≤ᵀ M₀.oracle :=
    (hcA.turingReducible hdom₀).trans
      (hd₀.infinite_compl.turingEquivalent_nth.1.trans (Set.turingReducible_compl M₀))
  have hA_M₁ : A.oracle ≤ᵀ M₁.oracle :=
    (hcA.turingReducible hdom₁).trans
      (hd₁.infinite_compl.turingEquivalent_nth.1.trans (Set.turingReducible_compl M₁))
  exact isDelta_one_empty_iff_computablePred.mpr
    (hmp.computablePred_of_turingReducible hA_M₀ hA_M₁)

/-- Set-equality form of the Addendum proof of $\mathrm{Low}(\Pi^0_1\text{-IM}) = \Delta^0_1$. -/
theorem lowPi01IM_eq_delta01_addendum :
    lowPi01IM = {A : Set ℕ | TauCeti.ArithmeticalHierarchy.IsDelta ∅ 1 (· ∈ A)} := by
  ext A
  rw [mem_lowPi01IM_iff, Set.mem_ofPred_eq]
  exact isLowForPi01Immunity_iff_isDelta_one_addendum

/-! ### Intended-Domain Non-Vacuity and Sanity Witnesses -/

/-- Applying `exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred` to the halting
set `∅'` yields an infinite $\Pi^0_1(\emptyset')$ real `Y` that is $\Pi^0_1$-immune. -/
theorem exists_infinite_isPi_jump_empty_isPi01Immune :
    ∃ Y : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi (∅ : Set ℕ).jump 1 (· ∈ Y) ∧
      Y.Infinite ∧ IsPi01Immune Y :=
  exists_infinite_isPi_one_isPi01Immune_of_rePred_not_computablePred
    Set.rePred_jump_empty Set.not_computablePred_jump_empty

/-- Non-vacuity of non-trivial $\Pi^0_1$-immunity: there exists an infinite $\Pi^0_1$-immune set
`Y : Set ℕ`. -/
theorem exists_infinite_isPi01Immune : ∃ Y : Set ℕ, Y.Infinite ∧ IsPi01Immune Y := by
  obtain ⟨Y, -, hYinf, hYimm⟩ := exists_infinite_isPi_jump_empty_isPi01Immune
  exact ⟨Y, hYinf, hYimm⟩

/-- The halting set `∅'` does not belong to `lowPi01IM`. -/
theorem not_mem_lowPi01IM_jump_empty : (∅ : Set ℕ).jump ∉ lowPi01IM :=
  mt mem_lowPi01IM_iff_computablePred.mp Set.not_computablePred_jump_empty

/-- Post's simple set `TauCeti.postSimpleSet` does not belong to `lowPi01IM`. -/
theorem not_mem_lowPi01IM_postSimpleSet : TauCeti.postSimpleSet ∉ lowPi01IM :=
  mt mem_lowPi01IM_iff_computablePred.mp TauCeti.simple_postSimpleSet.not_computablePred

/-- The set `{n : ℕ | Even n}` of even natural numbers belongs to `lowPi01IM` under standard Lean
axioms. -/
theorem mem_lowPi01IM_even : {n : ℕ | Even n} ∈ lowPi01IM := by
  have heven : ComputablePred (· ∈ ({n : ℕ | Even n} : Set ℕ)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).computablePred.of_eq fun n ↦ Nat.even_iff.symm
  exact mem_lowPi01IM_iff.mpr (computablePred_imp_isLowForPi01Immunity heven)

/-- Joint noncomputable intended-domain witness for prefix-set maximal coding: on `A = ∅'`, there
exist $\emptyset'$-maximal sets `M, M₁` with `M₁ ≡ᵀ M ⊕ ∅'`. -/
theorem exists_not_computablePred_isMaximalIn_turingEquivalent_join :
    ∃ A M M₁ : Set ℕ, ¬ ComputablePred (· ∈ A) ∧ M.IsMaximalIn A ∧ M₁.IsMaximalIn A ∧
      M₁.oracle ≡ᵀ (M.join A).oracle := by
  obtain ⟨M, -, hM, -, -⟩ := exists_isMaximalIn_isMinimalPairIn (∅ : Set ℕ).jump
  obtain ⟨M₁, hM₁, heq⟩ := exists_isMaximalIn_turingEquivalent_join hM
  exact ⟨(∅ : Set ℕ).jump, M, M₁, Set.not_computablePred_jump_empty, hM, hM₁, heq⟩

/-- On the halting oracle `∅'`, not every $\emptyset'$-maximal set is c.e.: any
$\emptyset'$-maximal set `M₁ ≡ᵀ M ⊕ ∅'` strictly exceeds the greatest c.e. degree `∅'`. -/
theorem not_forall_isMaximalIn_rePred_jump_empty :
    ¬ ∀ M : Set ℕ, M.IsMaximalIn (∅ : Set ℕ).jump → REPred (· ∈ M) := by
  intro hall
  obtain ⟨M, -, hM, -, -⟩ := exists_isMaximalIn_isMinimalPairIn (∅ : Set ℕ).jump
  obtain ⟨M₁, hM₁, heq⟩ := exists_isMaximalIn_turingEquivalent_join hM
  have hM₁_le : M₁.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
    Set.isCETuringComplete_jump_empty.turingReducible (hall M₁ hM₁)
  exact hM.not_turingReducible
    (Set.turingReducible_join_left.trans (heq.2.trans hM₁_le))

end Papers.arxiv_2609_13297
