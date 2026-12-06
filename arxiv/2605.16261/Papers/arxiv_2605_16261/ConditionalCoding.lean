module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v1,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Kolmogorov.PrefixSymmetry
import CslibFrontier.Foundations.Computability.DistinctValues
import CslibFrontier.Foundations.Data.List.Primrec
import Mathlib.Computability.Primrec.List

/-!
# Conditional Universal Semimeasure and Conditional Levin Coding Theorem

This module develops the conditional algorithmic probability `condUniversalProb` and proves the
uniform **Conditional Levin Coding Theorem** (`arXiv:2605.16261`, §2, Theorem
`theorem:coding_theorem`):

* `condPrefixTable y n` provides a primitive-recursive monotone enumeration of the halting
  program–output pairs of `condUniversalPrefix y`.
* `IsCondLowerSemicomputable μ` defines lower semicomputability of a conditional real-valued
  function `μ : α → β → ℝ` via `IsLowerSemicomputable` on `α × β`.
* Using `condKraftChaitin_of_sum_le_one`, every lower-semicomputable conditional semimeasure
  satisfies `μ y x ≤ 2 ^ c * 2⁻¹ ^ K(x | y)` uniformly in `(y, x)`.
* Consequently, `condUniversalProb y x := (condUniversalPrefix y).universalProb x` is a maximal
  lower-semicomputable conditional semimeasure satisfying `|K(x | y) + log₂ m(x | y)| ≤ O(1)`.

## Main definitions

* `Papers.«arxiv-2605.16261».condPrefixCand` and `Papers.«arxiv-2605.16261».condPrefixTable`:
  primitive-recursive enumeration of halting pairs `(q, x)` for `condUniversalPrefix y`.
* `Papers.«arxiv-2605.16261».IsCondLowerSemicomputable`: lower-semicomputability of a conditional
  real-valued function `μ : α → β → ℝ`.
* `Papers.«arxiv-2605.16261».condUniversalProb`: conditional algorithmic probability
  `m(x | y) := (condUniversalPrefix y).universalProb x`.

## Main results

* `Papers.«arxiv-2605.16261».isCondLowerSemicomputable_condUniversalProb`: lower semicomputability
  of `condUniversalProb`.
* `Papers.«arxiv-2605.16261».exists_le_two_pow_mul_condUniversalPrefix_of_isCondLowerSemicomputable`
  gives the uniform coding bound `μ y x ≤ 2 ^ c * 2⁻¹ ^ K(x | y)`.
* `Papers.«arxiv-2605.16261».exists_mul_condUniversalProb_ge`: maximality of `condUniversalProb`.
* `Papers.«arxiv-2605.16261».cond_levin_coding` and
  `Papers.«arxiv-2605.16261».exists_abs_complexity_add_logb_condUniversalProb_le`: conditional
  Levin coding theorem (`theorem:coding_theorem`).
-/

public section

open scoped BigOperators Filter Topology

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Encodable Denumerable Nat.Partrec Filter

/-! ### Helper lemmas -/

private theorem complexity_le_of_ecomplexity_le {α : Type*} {M : DescriptionMethod α} {x : α}
    {n : ℕ} (h : M.ecomplexity x ≤ n) : M.complexity x ≤ n :=
  ENat.natCast_le_natCast.mp
    ((natCast_complexity (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)).trans_le h)

private theorem logb_two_inv_pow_nat (k : ℕ) :
    Real.logb 2 ((2 : ℝ)⁻¹ ^ k) = -(k : ℝ) := by
  rw [show (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]]
  exact Real.logb_rpow (by norm_num) (by norm_num)

private theorem logb_two_pow_mul_two_inv_pow (c k : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ k) = (c : ℝ) - (k : ℝ) := by
  rw [show (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ ((c : ℝ) - (k : ℝ)) by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, inv_pow]]
  exact Real.logb_rpow (by norm_num) (by norm_num)

/-! ### Effective enumeration of `condUniversalPrefix y` -/

/-- Candidate generator for the halting graph of `condUniversalPrefix y`: decodes `k` as a pair
`(q, n)` of a binary program and a step budget, and checks whether `q` has been accepted under
`condUniversalPrefix y` by step `n`. -/
def condPrefixCand (y k : ℕ) : Option (List Bool × ℕ) :=
  (decode (α := List Bool × ℕ) k).bind fun qn ↦
    ((parseCodeHeader qn.1).bind fun cp ↦
      (prefixAccepted (cp.1.curry y) qn.2).lookup cp.2).map fun x ↦ (qn.1, x)

/-- `condPrefixCand` is primitive recursive in `(y, k)`. -/
theorem primrec₂_condPrefixCand : Primrec₂ condPrefixCand := by
  have hparse : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ parseCodeHeader arg.2.1 :=
    primrec_parseCodeHeader.comp (Primrec.fst.comp Primrec.snd)
  have hlook : Primrec₂ fun (arg : (ℕ × ℕ) × (List Bool × ℕ)) (cp : Code × List Bool) ↦
      (prefixAccepted (cp.1.curry arg.1.1) arg.2.2).lookup cp.2 :=
    Primrec₂.mk <| primrec₂_prefixAccepted_lookup.comp
      (Primrec.pair
        (Code.primrec₂_curry.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hbind : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      (parseCodeHeader arg.2.1).bind fun cp ↦
        (prefixAccepted (cp.1.curry arg.1.1) arg.2.2).lookup cp.2 :=
    Primrec.option_bind hparse hlook
  have hmap : Primrec₂ fun (yk : ℕ × ℕ) (qn : List Bool × ℕ) ↦
      ((parseCodeHeader qn.1).bind fun cp ↦
        (prefixAccepted (cp.1.curry yk.1) qn.2).lookup cp.2).map fun x ↦ (qn.1, x) :=
    Primrec₂.mk <| Primrec.option_map hbind
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec₂.mk <| (Primrec.option_bind (Primrec.decode.comp Primrec.snd) hmap).of_eq
    fun _ ↦ rfl

/-- Deduplicated finite prefix of the halting graph of `condUniversalPrefix y` up to index `n`. -/
def condPrefixTable (y n : ℕ) : List (List Bool × ℕ) :=
  Nat.distinctValues (condPrefixCand y) n

/-- `condPrefixTable` is primitive recursive in `(y, n)`. -/
theorem primrec₂_condPrefixTable : Primrec₂ condPrefixTable :=
  Primrec.distinctValues primrec₂_condPrefixCand

/-- `condPrefixTable y` grows by list extension. -/
theorem condPrefixTable_prefix (y : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    condPrefixTable y m <+: condPrefixTable y n :=
  Nat.distinctValues_prefix (condPrefixCand y) hmn

/-- Every entry `(q, x)` of `condPrefixTable y n` is produced by `condUniversalPrefix y`. -/
theorem mem_condPrefixTable_produces {y n : ℕ} {q : List Bool} {x : ℕ}
    (h : (q, x) ∈ condPrefixTable y n) : (condUniversalPrefix y).Produces q x := by
  obtain ⟨k, -, hk⟩ := Nat.mem_distinctValues.mp h
  simp only [condPrefixCand, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
  obtain ⟨⟨q', t⟩, _, x', ⟨⟨c, p⟩, hcp, hlook⟩, hpair⟩ := hk
  cases hpair
  exact condUniversalPrefix_produces_iff.mpr
    ⟨c, p, hcp, ofPrefixCode_produces_iff.mpr ⟨t, mem_prefixAccepted_iff_lookup.mpr hlook⟩⟩

/-- `(condUniversalPrefix y).Produces q x` holds iff `(q, x)` appears in `condPrefixTable y n` for
some `n`. -/
theorem produces_iff_exists_mem_condPrefixTable {y : ℕ} {q : List Bool} {x : ℕ} :
    (condUniversalPrefix y).Produces q x ↔ ∃ n, (q, x) ∈ condPrefixTable y n := by
  constructor
  · intro hprod
    obtain ⟨c, p, hcp, hp⟩ := condUniversalPrefix_produces_iff.mp hprod
    obtain ⟨t, ht⟩ := ofPrefixCode_produces_iff.mp hp
    refine ⟨encode (q, t) + 1,
      Nat.mem_distinctValues.mpr ⟨encode (q, t), Nat.lt_succ_self _, ?_⟩⟩
    simp [condPrefixCand, hcp, mem_prefixAccepted_iff_lookup.mp ht]
  · rintro ⟨n, hn⟩
    exact mem_condPrefixTable_produces hn

/-- Programs appear without duplicates in `condPrefixTable y n`. -/
theorem nodup_map_fst_condPrefixTable (y n : ℕ) :
    ((condPrefixTable y n).map Prod.fst).Nodup := by
  refine (Nat.nodup_distinctValues (condPrefixCand y) n).map_on fun a ha b hb heq ↦ ?_
  have ha' := mem_condPrefixTable_produces ha
  have hb' := mem_condPrefixTable_produces hb
  rw [heq] at ha'
  exact Prod.ext heq (ha'.unique hb')

/-- Step-wise newly added entry of `condPrefixTable y` at step `i`. -/
def condPrefixTableNew (y i : ℕ) : Option (List Bool × ℕ) :=
  if (condPrefixTable y (i + 1)).length = (condPrefixTable y i).length then Option.none
  else condPrefixCand y i

/-- `condPrefixTableNew` is primitive recursive in `(y, i)`. -/
theorem primrec₂_condPrefixTableNew : Primrec₂ condPrefixTableNew := by
  have hlen : PrimrecPred fun p : ℕ × ℕ ↦
      (condPrefixTable p.1 (p.2 + 1)).length = (condPrefixTable p.1 p.2).length :=
    Primrec.eq.comp
      (Primrec.list_length.comp (primrec₂_condPrefixTable.comp Primrec.fst
        (Primrec.succ.comp Primrec.snd)))
      (Primrec.list_length.comp primrec₂_condPrefixTable)
  exact Primrec₂.mk <| (Primrec.ite hlen (Primrec.const Option.none)
    primrec₂_condPrefixCand).of_eq fun _ ↦ rfl

/-- When `condPrefixTableNew y i = some pw`, `pw` is newly appended at step `i + 1`. -/
theorem condPrefixTableNew_eq_some_iff {y i : ℕ} {pw : List Bool × ℕ} :
    condPrefixTableNew y i = some pw →
      condPrefixTable y (i + 1) = condPrefixTable y i ++ [pw] ∧
        pw ∉ condPrefixTable y i := by
  intro h
  dsimp only [condPrefixTableNew] at h
  split_ifs at h with hlen
  rw [condPrefixTable] at hlen ⊢
  rw [Nat.distinctValues, h] at hlen ⊢
  dsimp only at hlen ⊢
  split_ifs at hlen ⊢ with hmem
  · exact absurd rfl hlen
  · exact ⟨rfl, hmem⟩

/-- Every halting pair `(p, w)` of `condUniversalPrefix y` is emitted at a unique first step
`condPrefixTableNew y i = some (p, w)`. -/
theorem exists_condPrefixTableNew_of_produces {y : ℕ} {p : List Bool} {w : ℕ}
    (hp : (condUniversalPrefix y).Produces p w) :
    ∃ i : ℕ, condPrefixTableNew y i = some (p, w) := by
  obtain ⟨n, hn⟩ := produces_iff_exists_mem_condPrefixTable.mp hp
  classical
  have hex : ∃ m : ℕ, (p, w) ∈ condPrefixTable y m := ⟨n, hn⟩
  let m₀ := Nat.find hex
  have hm₀ : (p, w) ∈ condPrefixTable y m₀ := Nat.find_spec hex
  obtain ⟨i, hi⟩ : ∃ i, m₀ = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by rw [h0] at hm₀; cases hm₀
  have hnot : (p, w) ∉ condPrefixTable y i := Nat.find_min hex (by omega)
  obtain ⟨j, hj, hfj⟩ := Nat.mem_distinctValues.mp (hi ▸ hm₀)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact (hnot (Nat.mem_distinctValues.mpr ⟨j, hlt, hfj⟩)).elim
  · refine ⟨j, ?_⟩
    have htab : condPrefixTable y (j + 1) = condPrefixTable y j ++ [(p, w)] := by
      change Nat.distinctValues (condPrefixCand y) (j + 1) =
        Nat.distinctValues (condPrefixCand y) j ++ [(p, w)]
      rw [Nat.distinctValues, hfj]
      simp [show (p, w) ∉ Nat.distinctValues (condPrefixCand y) j from hnot]
    simp [condPrefixTableNew, htab, hfj]

/-! ### Conditional lower-semicomputable semimeasures and Coding Theorem -/

/-- A conditional real-valued function `μ : α → β → ℝ` is *lower semicomputable* when its uncurried
version `fun p : α × β ↦ μ p.1 p.2` is `IsLowerSemicomputable`. -/
@[expose] def IsCondLowerSemicomputable {α β : Type*} [Primcodable α] [Primcodable β]
    (μ : α → β → ℝ) : Prop :=
  IsLowerSemicomputable fun p : α × β ↦ μ p.1 p.2

/-- Conditional algorithmic probability `m(x | y) = (condUniversalPrefix y).universalProb x`. -/
noncomputable def condUniversalProb (y x : ℕ) : ℝ :=
  (condUniversalPrefix y).universalProb x

/-- Defining equation for `condUniversalProb`. -/
theorem condUniversalProb_eq (y x : ℕ) :
    condUniversalProb y x = (condUniversalPrefix y).universalProb x := by
  rfl

/-- Nonnegativity of `condUniversalProb`. -/
theorem condUniversalProb_nonneg (y x : ℕ) : 0 ≤ condUniversalProb y x :=
  universalProb_nonneg _ _

/-- Summability of `condUniversalProb y`. -/
theorem summable_condUniversalProb (y : ℕ) : Summable (condUniversalProb y) :=
  (isPrefixFree_condUniversalPrefix y).summable_universalProb

/-- Semimeasure bound `∑' x, condUniversalProb y x ≤ 1`. -/
theorem tsum_condUniversalProb_le_one (y : ℕ) : ∑' x : ℕ, condUniversalProb y x ≤ 1 := by
  simp only [condUniversalProb]
  rw [(isPrefixFree_condUniversalPrefix y).tsum_universalProb_eq_chaitinOmega]
  exact (isPrefixFree_condUniversalPrefix y).chaitinOmega_le_one

/-- Shortest-program lower bound `2⁻¹ ^ K(x | y) ≤ m(x | y)`. -/
theorem two_inv_pow_complexity_condUniversalPrefix_le (y x : ℕ) :
    (2 : ℝ)⁻¹ ^ (condUniversalPrefix y).complexity x ≤ condUniversalProb y x :=
  two_inv_pow_complexity_le_universalProb (isPrefixFree_condUniversalPrefix y)
    (ecomplexity_condUniversalPrefix_ne_top y x)

/-- Positivity `0 < m(x | y)`. -/
theorem condUniversalProb_pos (y x : ℕ) : 0 < condUniversalProb y x :=
  lt_of_lt_of_le (by positivity) (two_inv_pow_complexity_condUniversalPrefix_le y x)

/-- Any primitive-recursively filtered conditional halting weight sum of `condUniversalPrefix` is
lower semicomputable. -/
theorem isCondLowerSemicomputable_condUniversalPrefix_filtered
    {flt : ℕ → ℕ → Bool} (hflt : Primrec₂ flt) :
    IsCondLowerSemicomputable fun y b : ℕ ↦
      ∑' p : {p : List Bool // ∃ x, (condUniversalPrefix y).Produces p x ∧ flt b x = true},
        (2 : ℝ)⁻¹ ^ p.1.length := by
  let L : (ℕ × ℕ) → ℕ → List (List Bool) := fun yb n ↦
    ((condPrefixTable yb.1 n).filter fun qx ↦ flt yb.2 qx.2).map Prod.fst
  have hL : Primrec fun ybn : (ℕ × ℕ) × ℕ ↦ L ybn.1 ybn.2 := by
    have hitem : Primrec₂ fun (ybn : (ℕ × ℕ) × ℕ) (qx : List Bool × ℕ) ↦
        if flt ybn.1.2 qx.2 = true then [qx.1] else [] := by
      have hp : PrimrecPred fun arg : ((ℕ × ℕ) × ℕ) × (List Bool × ℕ) ↦
          flt arg.1.1.2 arg.2.2 = true :=
        Primrec.eq.comp
          (hflt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd))
          (Primrec.const true)
      exact Primrec₂.mk <| Primrec.ite hp
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
        (Primrec.const [])
    have hflat : Primrec fun ybn : (ℕ × ℕ) × ℕ ↦
        (condPrefixTable ybn.1.1 ybn.2).flatMap fun qx ↦
          if flt ybn.1.2 qx.2 = true then [qx.1] else [] :=
      Primrec.list_flatMap
        (primrec₂_condPrefixTable.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) hitem
    refine hflat.of_eq fun ybn ↦ ?_
    dsimp only [L]
    induction condPrefixTable ybn.1.1 ybn.2 with
    | nil => simp
    | cons hd tl ih => by_cases h : flt ybn.1.2 hd.2 = true <;> simp [h, ih]
  let num : (ℕ × ℕ) → ℕ → ℕ := fun yb n ↦ codeScaledSum (L yb n)
  let den : (ℕ × ℕ) → ℕ → ℕ := fun yb n ↦ 2 ^ codeMaxLen (L yb n)
  have hnum : Computable₂ num := (primrec_codeScaledSum.comp hL).to_comp.to₂
  have hden : Computable₂ den :=
    ((primrec_two_pow.comp primrec_codeMaxLen).comp hL).to_comp.to₂
  have hval (yb : ℕ × ℕ) (n : ℕ) :
      (num yb n : ℝ) / (den yb n : ℝ) =
        ((L yb n).map fun w : List Bool ↦ (2 : ℝ)⁻¹ ^ w.length).sum := by
    have hcast : ((2 ^ codeMaxLen (L yb n) : ℕ) : ℝ) = (2 : ℝ) ^ codeMaxLen (L yb n) := by
      push_cast; rfl
    change (codeScaledSum (L yb n) : ℝ) / ((2 ^ codeMaxLen (L yb n) : ℕ) : ℝ) = _
    rw [hcast, div_eq_iff (by positivity)]
    exact natCast_codeScaledSum (L yb n)
  have hmono (yb : ℕ × ℕ) : Monotone fun n ↦ (num yb n : ℝ) / (den yb n : ℝ) := fun m n hmn ↦ by
    obtain ⟨t, ht⟩ := condPrefixTable_prefix yb.1 hmn
    have ⟨tail, htail⟩ : L yb m <+: L yb n := by
      dsimp only [L]
      rw [← ht, List.filter_append, List.map_append]
      exact List.prefix_append _ _
    simp only [hval, ← htail, List.map_append, List.sum_append, le_add_iff_nonneg_right]
    exact List.sum_nonneg fun _ hr ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      positivity
  have htend (yb : ℕ × ℕ) : Tendsto (fun n ↦ (num yb n : ℝ) / (den yb n : ℝ)) atTop
      (𝓝 (∑' p : {p : List Bool //
        ∃ x, (condUniversalPrefix yb.1).Produces p x ∧ flt yb.2 x = true},
        (2 : ℝ)⁻¹ ^ p.1.length)) := by
    classical
    let S := {p : List Bool // ∃ x, (condUniversalPrefix yb.1).Produces p x ∧ flt yb.2 x = true}
    let embS : S → (condUniversalPrefix yb.1).haltingSet :=
      fun p ↦ ⟨p.1, p.2.choose, p.2.choose_spec.1⟩
    have hembS : Function.Injective embS := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : (condUniversalPrefix yb.1).haltingSet ↦ z.1) h)
    have hs : Summable fun p : S ↦ (2 : ℝ)⁻¹ ^ p.1.length :=
      (isPrefixFree_condUniversalPrefix yb.1).summable_two_inv_pow_length.comp_injective hembS
    have hsub_fin (n : ℕ) : ((L yb n).toFinset : Set (List Bool)) ⊆
        {p : List Bool | ∃ x, (condUniversalPrefix yb.1).Produces p x ∧ flt yb.2 x = true} := by
      intro w hw
      rw [Finset.mem_coe, List.mem_toFinset] at hw
      obtain ⟨⟨q, x⟩, hmem, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_filter] at hmem
      exact ⟨x, mem_condPrefixTable_produces hmem.1, hmem.2⟩
    have hsum_eq (n : ℕ) :
        (num yb n : ℝ) / (den yb n : ℝ) = ∑ w ∈ (L yb n).toFinset, (2 : ℝ)⁻¹ ^ w.length := by
      rw [hval yb n]
      have hnodup : (L yb n).Nodup :=
        (nodup_map_fst_condPrefixTable yb.1 n).sublist
          (List.Sublist.map Prod.fst List.filter_sublist)
      exact (List.sum_toFinset (fun w : List Bool ↦ (2 : ℝ)⁻¹ ^ w.length) hnodup).symm
    have hle_tsum (n : ℕ) :
        (num yb n : ℝ) / (den yb n : ℝ) ≤ ∑' p : S, (2 : ℝ)⁻¹ ^ p.1.length := by
      rw [hsum_eq n]
      let fEmb : {w : List Bool // w ∈ (L yb n).toFinset} ↪ S :=
        ⟨fun x ↦ ⟨x.1, hsub_fin n x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.1) h)⟩
      let F : Finset S := (L yb n).toFinset.attach.map fEmb
      have hF : ∑ p ∈ F, (2 : ℝ)⁻¹ ^ p.1.length =
          ∑ w ∈ (L yb n).toFinset, (2 : ℝ)⁻¹ ^ w.length := by
        rw [Finset.sum_map]
        exact Finset.sum_attach (L yb n).toFinset fun w ↦ (2 : ℝ)⁻¹ ^ w.length
      rw [← hF]
      exact hs.sum_le_tsum F fun _ _ ↦ by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Finset S, (∑' p : S, (2 : ℝ)⁻¹ ^ p.1.length) - ε <
        ∑ p ∈ F₀, (2 : ℝ)⁻¹ ^ p.1.length := by
      by_contra! hall
      linarith [hs.tsum_le_of_sum_le hall]
    have hex_n : ∀ p : S, ∃ n, p.1 ∈ L yb n := fun ⟨p, x, hx, hfx⟩ ↦
      let ⟨n, hn⟩ := produces_iff_exists_mem_condPrefixTable.mp hx
      ⟨n, List.mem_map.mpr ⟨(p, x), List.mem_filter.mpr ⟨hn, hfx⟩, rfl⟩⟩
    refine ⟨F₀.sup fun p ↦ Nat.find (hex_n p), fun n hn ↦ ?_⟩
    have hsub : F₀.image Subtype.val ⊆ (L yb n).toFinset :=
      Finset.image_subset_iff.mpr fun p hpF ↦ by
        obtain ⟨t, ht⟩ := condPrefixTable_prefix yb.1 ((Finset.le_sup hpF).trans hn)
        have hm := Nat.find_spec (hex_n p)
        dsimp only [L] at hm ⊢
        exact List.mem_toFinset.mpr (by simp [← ht, List.filter_append, hm])
    have hle_approx : ∑ p ∈ F₀, (2 : ℝ)⁻¹ ^ p.1.length ≤ (num yb n : ℝ) / (den yb n : ℝ) := by
      rw [← Finset.sum_image (f := fun w : List Bool ↦ (2 : ℝ)⁻¹ ^ w.length)
        fun _ _ _ _ h ↦ Subtype.ext h, hsum_eq n]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hle_tsum n]
  exact isLowerSemicomputable_of_computable_monotone_tendsto hnum hden
    (fun _ _ ↦ Nat.two_pow_pos _) hmono htend

/-- `condUniversalProb` is a lower-semicomputable conditional semimeasure. -/
theorem isCondLowerSemicomputable_condUniversalProb :
    IsCondLowerSemicomputable condUniversalProb := by
  have hflt : Primrec₂ fun b x : ℕ ↦ decide (x = b) :=
    Primrec₂.mk <| Primrec.eq.decide.comp Primrec.snd Primrec.fst
  have hbase := isCondLowerSemicomputable_condUniversalPrefix_filtered hflt
  refine hbase.of_eq fun ⟨⟨y, x⟩, a, b⟩ ↦ ?_
  dsimp only [condUniversalProb, universalProb]
  have heq :
      (∑' p : {p : List Bool //
        ∃ x', (condUniversalPrefix y).Produces p x' ∧ decide (x' = x) = true},
        (2 : ℝ)⁻¹ ^ p.1.length) =
      ∑' p : {p : List Bool // (condUniversalPrefix y).Produces p x}, (2 : ℝ)⁻¹ ^ p.1.length := by
    let e : {p : List Bool //
        ∃ x', (condUniversalPrefix y).Produces p x' ∧ decide (x' = x) = true} ≃
        {p : List Bool // (condUniversalPrefix y).Produces p x} :=
      { toFun := fun p ↦ ⟨p.1, by obtain ⟨x', hx', heq⟩ := p.2; rwa [of_decide_eq_true heq] at hx'⟩
        invFun := fun p ↦ ⟨p.1, ⟨x, p.2, by simp⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq fun p ↦ (2 : ℝ)⁻¹ ^ p.1.length
  rw [heq]

private theorem two_inv_pow_cond_rePred {μ : ℕ → ℕ → ℝ} (hμ : IsCondLowerSemicomputable μ) :
    REPred fun p : (ℕ × ℕ) × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.2 + 1) < μ p.1.1 p.1.2 := by
  have hpow : Primrec fun n : ℕ ↦ 2 ^ (n + 1) - 1 :=
    Primrec.nat_sub.comp (primrec_two_pow.comp Primrec.succ) (Primrec.const 1)
  have hf : Computable fun p : (ℕ × ℕ) × ℕ ↦ (p.1, 1, 2 ^ (p.2 + 1) - 1) :=
    Computable.pair Computable.fst
      (Computable.pair (Computable.const 1) (hpow.to_comp.comp Computable.snd))
  refine (hμ.comp hf).of_eq fun ⟨⟨y, x⟩, k⟩ ↦ ?_
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : ((2 ^ (k + 1) - 1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by
    rw [Nat.sub_add_cancel hpos]; push_cast; rfl
  dsimp only
  rw [Nat.cast_one, hsub, one_div, inv_pow]

private theorem sum_Icc_two_inv_pow_eq (k₀ m : ℕ) :
    ∑ k ∈ Finset.Icc k₀ (k₀ + m), (2 : ℝ)⁻¹ ^ (k + 2) =
      (2 : ℝ)⁻¹ ^ (k₀ + 1) - (2 : ℝ)⁻¹ ^ (k₀ + m + 2) := by
  induction m with
  | zero => simp [pow_succ]; ring
  | succ m ih =>
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : (2 : ℝ)⁻¹ ^ (k₀ + m + 1 + 2) = (2 : ℝ)⁻¹ ^ (k₀ + m + 2) * (2 : ℝ)⁻¹ := by
      rw [show k₀ + m + 1 + 2 = (k₀ + m + 2) + 1 by omega, pow_succ]
    rw [h1]; ring

private theorem sum_Icc_two_inv_pow_le (k₀ kM : ℕ) :
    ∑ k ∈ Finset.Icc k₀ kM, (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1) := by
  by_cases hle : k₀ ≤ kM
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [sum_Icc_two_inv_pow_eq]
    exact sub_le_self _ (by positivity)
  · simp [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hle)]

/-- Core **uniform conditional Levin coding lemma**: for every lower-semicomputable conditional
semimeasure `μ : ℕ → ℕ → ℝ`, there is a uniform constant `c` such that `K(x | y) ≤ k + c`
whenever `2⁻¹ ^ (k + 1) < μ y x`. -/
theorem exists_le_ecomplexity_condUniversalPrefix_of_isCondLowerSemicomputable
    {μ : ℕ → ℕ → ℝ} (hnonneg : ∀ y x, 0 ≤ μ y x) (hsummable : ∀ y, Summable (μ y))
    (hle : ∀ y, ∑' x, μ y x ≤ 1) (hμ : IsCondLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ y x k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < μ y x →
      (condUniversalPrefix y).ecomplexity x ≤ k + c := by
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp (two_inv_pow_cond_rePred hμ)
  let firstAccept : ℕ → ℕ → Bool := fun y s ↦
    let x := s.unpair.1.unpair.1
    let k := s.unpair.1.unpair.2
    let t := s.unpair.2
    let z := encode ((y, x), k)
    (Code.evaln t e z).isSome && (decide (t = 0) || (Code.evaln (t - 1) e z).isNone)
  let req : ℕ → ℕ → Option (ℕ × ℕ) := fun y s ↦
    if firstAccept y s then some (s.unpair.1.unpair.2 + 2, s.unpair.1.unpair.1)
    else Option.none
  have hfirst_prim : Primrec₂ firstAccept := by
    have hx : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    have hk : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.1.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    have ht : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hz : Primrec fun p : ℕ × ℕ ↦
        encode ((p.1, p.2.unpair.1.unpair.1), p.2.unpair.1.unpair.2) :=
      Primrec.encode.comp (Primrec.pair (Primrec.pair Primrec.fst hx) hk)
    have hev : Primrec fun p : ℕ × ℕ ↦
        Code.evaln p.2.unpair.2 e (encode ((p.1, p.2.unpair.1.unpair.1), p.2.unpair.1.unpair.2)) :=
      Code.primrec_evaln.comp (Primrec.pair (Primrec.pair ht (Primrec.const e)) hz)
    have hevprev : Primrec fun p : ℕ × ℕ ↦
        Code.evaln (p.2.unpair.2 - 1) e
          (encode ((p.1, p.2.unpair.1.unpair.1), p.2.unpair.1.unpair.2)) :=
      Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair (Primrec.nat_sub.comp ht (Primrec.const 1)) (Primrec.const e))
          hz)
    have hnone : Primrec fun p : ℕ × ℕ ↦
        (Code.evaln (p.2.unpair.2 - 1) e
          (encode ((p.1, p.2.unpair.1.unpair.1), p.2.unpair.1.unpair.2))).isNone :=
      (Primrec.option_casesOn hevprev (Primrec.const true) (Primrec.const false).to₂).of_eq
        fun p ↦ by cases Code.evaln (p.2.unpair.2 - 1) e _ <;> rfl
    have hsome : Primrec fun p : ℕ × ℕ ↦
        (Code.evaln p.2.unpair.2 e
          (encode ((p.1, p.2.unpair.1.unpair.1), p.2.unpair.1.unpair.2))).isSome :=
      (Primrec.option_casesOn hev (Primrec.const false) (Primrec.const true).to₂).of_eq
        fun p ↦ by cases Code.evaln p.2.unpair.2 e _ <;> rfl
    exact Primrec₂.mk <| Primrec.and.comp hsome
      (Primrec.or.comp (Primrec.eq.decide.comp ht (Primrec.const 0)) hnone)
  have hreq_comp : Computable₂ req := by
    have hpred : PrimrecPred fun p : ℕ × ℕ ↦ firstAccept p.1 p.2 = true :=
      Primrec.eq.comp hfirst_prim (Primrec.const true)
    have hsome : Primrec fun p : ℕ × ℕ ↦
        some (p.2.unpair.1.unpair.2 + 2, p.2.unpair.1.unpair.1) :=
      Primrec.option_some.comp <| Primrec.pair
        (Primrec.nat_add.comp
          (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
          (Primrec.const 2))
        (Primrec.fst.comp (Primrec.unpair.comp
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
    exact ((Primrec.ite hpred hsome (Primrec.const Option.none)).of_eq fun _ ↦ rfl).to_comp.to₂
  have hreq_eq {y s ℓ x : ℕ} : req y s = some (ℓ, x) ↔
      ∃ k, ℓ = k + 2 ∧ firstAccept y s = true ∧ s.unpair.1 = Nat.pair x k := by
    dsimp only [req]
    split_ifs with hacc
    · simp only [Option.some.injEq, Prod.mk.injEq, hacc, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨s.unpair.1.unpair.2, rfl, (Nat.pair_unpair s.unpair.1).symm⟩
      · rintro ⟨k, rfl, hs1⟩
        simp [hs1]
    · simp [hacc]
  have hreq_spec {y s k x : ℕ} (hs : req y s = some (k + 2, x)) :
      (2 : ℝ)⁻¹ ^ (k + 1) < μ y x := by
    obtain ⟨k', hk, hacc, hs1⟩ := hreq_eq.mp hs
    have hk' : k' = k := by omega
    subst k'
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ |>.mp hacc).1
    have hpair : s.unpair.1.unpair = (x, k) := by rw [hs1, Nat.unpair_pair]
    have hx : s.unpair.1.unpair.1 = x := congrArg Prod.fst hpair
    have hk2 : s.unpair.1.unpair.2 = k := congrArg Prod.snd hpair
    rw [hx, hk2] at hw
    exact (he ((y, x), k)).mpr (Part.dom_iff_mem.mpr ⟨w, Code.evaln_complete.mpr ⟨s.unpair.2, hw⟩⟩)
  have hnot_lt {y a b : ℕ} (hab : a.unpair.2 < b.unpair.2) (hs1 : a.unpair.1 = b.unpair.1)
      (ha : firstAccept y a = true) (hb : firstAccept y b = true) : False := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ |>.mp ha).1
    rcases Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hb).2 with h0 | hnone
    · exact absurd (of_decide_eq_true h0) (by omega)
    · have hsome := Code.evaln_mono (show a.unpair.2 ≤ b.unpair.2 - 1 by omega) (hs1 ▸ hw)
      have hval : Code.evaln (b.unpair.2 - 1) e
          (Nat.pair (Nat.pair y b.unpair.1.unpair.1) b.unpair.1.unpair.2) = some w :=
        Option.mem_def.mp hsome
      simp [hval] at hnone
  have hreq_unique {y s₁ s₂ x k : ℕ}
      (hs₁ : req y s₁ = some (k + 2, x)) (hs₂ : req y s₂ = some (k + 2, x)) : s₁ = s₂ := by
    obtain ⟨k₁, hk₁, ha₁, hz₁⟩ := hreq_eq.mp hs₁
    obtain ⟨k₂, hk₂, ha₂, hz₂⟩ := hreq_eq.mp hs₂
    have hk₁' : k₁ = k := by omega
    have hk₂' : k₂ = k := by omega
    subst k₁ k₂
    have hz : s₁.unpair.1 = s₂.unpair.1 := hz₁.trans hz₂.symm
    have ht : s₁.unpair.2 = s₂.unpair.2 := by
      rcases lt_trichotomy s₁.unpair.2 s₂.unpair.2 with hlt | heq | hlt
      · exact (hnot_lt hlt hz ha₁ ha₂).elim
      · exact heq
      · exact (hnot_lt hlt hz.symm ha₂ ha₁).elim
    exact Nat.pair_unpair s₁ ▸ Nat.pair_unpair s₂ ▸ congrArg₂ Nat.pair hz ht
  have hbound (y n : ℕ) : ∑ i ∈ Finset.range n,
      (match req y i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1 := by
    classical
    let I := (Finset.range n).filter fun i ↦ (req y i).isSome
    let tag (i : I) : ℕ × ℕ :=
      let ℓx := (req y i.1).get (Finset.mem_filter.mp i.2).2
      (ℓx.2, ℓx.1 - 2)
    have htag_spec (i : I) : req y i.1 = some ((tag i).2 + 2, (tag i).1) := by
      obtain ⟨⟨ℓ, x⟩, hsi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp i.2).2
      obtain ⟨k, rfl, -, -⟩ := hreq_eq.mp hsi
      simp [tag, hsi]
    have htag_inj : Function.Injective tag := fun i₁ i₂ hteq ↦
      Subtype.ext (hreq_unique (htag_spec i₁) (hteq ▸ htag_spec i₂))
    let S : Finset (ℕ × ℕ) := I.attach.image tag
    have hsum_I : ∑ i ∈ Finset.range n,
        (match req y i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) =
        ∑ p ∈ S, (2 : ℝ)⁻¹ ^ (p.2 + 2) := by
      have h1 : ∑ i ∈ Finset.range n,
          (match req y i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) =
          ∑ i ∈ I,
            (match req y i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by cases req y i <;> simp
      rw [h1, ← Finset.sum_attach I, Finset.sum_image fun _ _ _ _ h ↦ htag_inj h]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [htag_spec i]
    have hS_lt : ∀ p ∈ S, (2 : ℝ)⁻¹ ^ (p.2 + 1) < μ y p.1 := fun p hp ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact hreq_spec (htag_spec i)
    rw [hsum_I, ← Finset.sum_fiberwise_of_maps_to (t := S.image Prod.fst)
      (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp) (fun p ↦ (2 : ℝ)⁻¹ ^ (p.2 + 2))]
    calc ∑ x ∈ S.image Prod.fst, ∑ p ∈ S with p.1 = x, (2 : ℝ)⁻¹ ^ (p.2 + 2)
        ≤ ∑ x ∈ S.image Prod.fst, μ y x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          let K := (S.filter fun p ↦ p.1 = x).image Prod.snd
          have hK_eq : ∑ p ∈ S with p.1 = x, (2 : ℝ)⁻¹ ^ (p.2 + 2) =
              ∑ k ∈ K, (2 : ℝ)⁻¹ ^ (k + 2) := by
            refine (Finset.sum_image (f := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 2)) ?_).symm
            intro p₁ hp₁ p₂ hp₂ hpeq
            simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) hpeq
          rw [hK_eq]
          obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hx
          have hne : K.Nonempty :=
            ⟨p₀.2, Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp₀, rfl⟩)⟩
          let k₀ := K.min' hne
          let kM := K.max' hne
          obtain ⟨pmin, hpmin, hpm_snd⟩ := Finset.mem_image.mp (Finset.min'_mem K hne)
          rw [Finset.mem_filter] at hpmin
          have hlt_x : (2 : ℝ)⁻¹ ^ (k₀ + 1) < μ y p₀.1 := by
            have := hS_lt pmin hpmin.1
            rwa [hpmin.2, hpm_snd] at this
          have hK_sub : K ⊆ Finset.Icc k₀ kM := fun k hk ↦
            Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
          exact ((Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ ↦ by positivity).trans
            (sum_Icc_two_inv_pow_le k₀ kM)).trans hlt_x.le
      _ ≤ ∑' x, μ y x := (hsummable y).sum_le_tsum _ fun _ _ ↦ hnonneg y _
      _ ≤ 1 := hle y
  obtain ⟨c, hc⟩ := condKraftChaitin_of_sum_le_one hreq_comp hbound
  refine ⟨c + 2, fun y x k hk ↦ ?_⟩
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp ((he ((y, x), k)).mp hk)
  obtain ⟨t₁, ht₁⟩ := Code.evaln_complete.mp hw
  classical
  have hex_t : ∃ m, (Code.evaln m e (encode ((y, x), k))).isSome = true :=
    ⟨t₁, Option.isSome_iff_exists.mpr ⟨w, ht₁⟩⟩
  let t := Nat.find hex_t
  have ht : firstAccept y (Nat.pair (Nat.pair x k) t) = true := by
    simp only [firstAccept, t, Nat.unpair_pair, Nat.find_spec hex_t, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq]
    exact or_iff_not_imp_left.mpr fun h0 ↦ Option.isNone_iff_eq_none.mpr
      (Option.not_isSome_iff_eq_none.mp
        (Nat.find_min hex_t (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)))
  have hreq_val : req y (Nat.pair (Nat.pair x k) t) = some (k + 2, x) :=
    hreq_eq.mpr ⟨k, rfl, ht, by simp⟩
  calc (condUniversalPrefix y).ecomplexity x ≤ ((k + 2 : ℕ) : ℕ∞) + c := hc y _ (k + 2) x hreq_val
    _ = (k : ℕ∞) + ((c + 2 : ℕ) : ℕ∞) := by push_cast; ring

/-- Uniform conditional coding upper bound: for every lower-semicomputable conditional semimeasure
`μ : ℕ → ℕ → ℝ`, `μ y x ≤ 2 ^ c * 2⁻¹ ^ K(x | y)` uniformly in `y, x`. -/
theorem exists_le_two_pow_mul_condUniversalPrefix_of_isCondLowerSemicomputable
    {μ : ℕ → ℕ → ℝ} (hnonneg : ∀ y x, 0 ≤ μ y x) (hsummable : ∀ y, Summable (μ y))
    (hle : ∀ y, ∑' x, μ y x ≤ 1) (hμ : IsCondLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ y x : ℕ, μ y x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefix y).complexity x := by
  obtain ⟨c, hc⟩ :=
    exists_le_ecomplexity_condUniversalPrefix_of_isCondLowerSemicomputable hnonneg hsummable hle hμ
  refine ⟨c, fun y x ↦ ?_⟩
  by_cases hx : 0 < μ y x
  · have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < μ y x := by
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact (htend.eventually (Iio_mem_nhds hx)).exists
    classical
    let k₀ := Nat.find hex
    have hk₀ : (2 : ℝ)⁻¹ ^ (k₀ + 1) < μ y x := Nat.find_spec hex
    have hkle : (condUniversalPrefix y).complexity x ≤ k₀ + c :=
      complexity_le_of_ecomplexity_le (mod_cast hc y x k₀ hk₀)
    have hpow_anti : ∀ {a b : ℕ}, a ≤ b → (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ a := fun hab ↦
      pow_le_pow_of_le_one (by positivity) (by norm_num) hab
    by_cases h0 : k₀ = 0
    · calc μ y x ≤ 1 := ((hsummable y).le_tsum x fun _ _ ↦ hnonneg y _).trans (hle y)
        _ = (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ c := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        _ ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefix y).complexity x :=
          mul_le_mul_of_nonneg_left (hpow_anti (by omega)) (by positivity)
    · have hμ_le : μ y x ≤ (2 : ℝ)⁻¹ ^ k₀ := by
        refine le_of_not_gt ?_
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] using
          Nat.find_min hex (show k₀ - 1 < k₀ by omega)
      calc μ y x ≤ (2 : ℝ)⁻¹ ^ k₀ := hμ_le
        _ = (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (k₀ + c) := by
          rw [pow_add, mul_comm ((2 : ℝ)⁻¹ ^ k₀), ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
        _ ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefix y).complexity x :=
          mul_le_mul_of_nonneg_left (hpow_anti hkle) (by positivity)
  · have h0 : μ y x = 0 := le_antisymm (le_of_not_gt hx) (hnonneg y x)
    rw [h0]
    positivity

/-- **Maximality of the conditional universal semimeasure**: `condUniversalProb` multiplicatively
dominates every lower-semicomputable conditional semimeasure uniformly in `y, x`. -/
theorem exists_mul_condUniversalProb_ge
    {μ : ℕ → ℕ → ℝ} (hnonneg : ∀ y x, 0 ≤ μ y x) (hsummable : ∀ y, Summable (μ y))
    (hle : ∀ y, ∑' x, μ y x ≤ 1) (hμ : IsCondLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ y x : ℕ, μ y x ≤ (2 : ℝ) ^ c * condUniversalProb y x := by
  obtain ⟨c, hc⟩ :=
    exists_le_two_pow_mul_condUniversalPrefix_of_isCondLowerSemicomputable hnonneg hsummable hle hμ
  exact ⟨c, fun y x ↦ (hc y x).trans
    (mul_le_mul_of_nonneg_left (two_inv_pow_complexity_condUniversalPrefix_le y x) (by positivity))⟩

/-- **Conditional Levin Coding Theorem** (exponential form, `arXiv:2605.16261`, Theorem
`theorem:coding_theorem`): `2⁻¹ ^ K(x | y) ≤ m(x | y) ≤ 2^c * 2⁻¹ ^ K(x | y)` uniformly. -/
theorem cond_levin_coding :
    ∃ c : ℕ, ∀ y x : ℕ,
      (2 : ℝ)⁻¹ ^ (condUniversalPrefix y).complexity x ≤ condUniversalProb y x ∧
      condUniversalProb y x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefix y).complexity x := by
  obtain ⟨c, hc⟩ := exists_le_two_pow_mul_condUniversalPrefix_of_isCondLowerSemicomputable
    condUniversalProb_nonneg summable_condUniversalProb tsum_condUniversalProb_le_one
    isCondLowerSemicomputable_condUniversalProb
  exact ⟨c, fun y x ↦ ⟨two_inv_pow_complexity_condUniversalPrefix_le y x, hc y x⟩⟩

/-- **Conditional Levin Coding Theorem** (logarithmic form, `arXiv:2605.16261`, Theorem
`theorem:coding_theorem`): `|K(x | y) + log₂ m(x | y)| ≤ c` uniformly in `y, x`. -/
theorem exists_abs_complexity_add_logb_condUniversalProb_le :
    ∃ c : ℕ, ∀ y x : ℕ,
      |((condUniversalPrefix y).complexity x : ℝ) + Real.logb 2 (condUniversalProb y x)| ≤ c := by
  obtain ⟨c, hc⟩ := cond_levin_coding
  refine ⟨c, fun y x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hc y x
  have hm_pos : 0 < condUniversalProb y x := condUniversalProb_pos y x
  have hlog_lo := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  have hlog_hi := Real.logb_le_logb_of_le (b := 2) (by norm_num) hm_pos hhi
  rw [logb_two_inv_pow_nat] at hlog_lo
  rw [logb_two_pow_mul_two_inv_pow] at hlog_hi
  rw [abs_le]
  constructor <;> linarith

end Papers.arxiv_2605_16261
