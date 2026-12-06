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

public import Papers.arxiv_2605_16261.ConditionalCoding
import CslibFrontier.Foundations.Data.List.Primrec
import Mathlib.Computability.Primrec.List

/-!
# Conditional Exact Chain Rule and Plain-vs-Prefix Equivalence

This module proves the **Conditional Exact Chain Rule** (`arXiv:2605.16261`, §2, Theorem
`theorem:chain_rule`) and its consequences on `ℕ`:

* `|K(x, y | z) - K(x | z) - K(y | x, K(x | z), z)| ≤ O(1)`,
* `K(y | z) ≤ K(x | z) + K(y | x) + O(1)` (Corollary `cor:ch`),
* `|K(x, K(x | y) | y) - K(x | y)| ≤ O(1)` (Proposition `prop:self_sufficiency`),
* `|C(x) - K(x | C(x))| ≤ O(1)` (Proposition `prop:plain_prefix`, Shen–Uspensky–Vereshchagin
  Theorem 72), and
* `C(x) ≤ q → K(x | q) ≤ q + O(1)` and `K(x | q) ≤ q → C(x) ≤ q + O(1)`
  (Corollary `cor:equivalence_bounds`).

## Main results

* `Papers.«arxiv-2605.16261».exists_abs_complexity_condUniversalPrefix_pair_sub_le`: exact
  conditional chain rule (`theorem:chain_rule`).
* `Papers.«arxiv-2605.16261».exists_complexity_condUniversalPrefix_triangle`: Corollary `cor:ch`.
* `Papers.«arxiv-2605.16261».exists_abs_complexity_condUniversalPrefix_self_sufficiency`:
  Proposition `prop:self_sufficiency`.
* `Papers.«arxiv-2605.16261».exists_abs_complexity_universal_sub_condUniversalPrefix_le`:
  Proposition `prop:plain_prefix`.
* `Papers.«arxiv-2605.16261».exists_complexity_condUniversalPrefix_le_of_universal_le` and
  `Papers.«arxiv-2605.16261».exists_complexity_universal_le_of_condUniversalPrefix_le`:
  Corollary `cor:equivalence_bounds`.
-/

public section

open scoped BigOperators Filter Topology

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Encodable Denumerable Nat.Partrec Filter

/-! ### Helper arithmetic and description-method lemmas -/

private theorem complexity_le_of_ecomplexity_le' {α : Type*} {M : DescriptionMethod α} {x : α}
    {n : ℕ} (h : M.ecomplexity x ≤ n) : M.complexity x ≤ n :=
  ENat.natCast_le_natCast.mp
    ((natCast_complexity (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)).trans_le h)

private theorem exists_length_eq_complexity' {α : Type*} {M : DescriptionMethod α} {x : α}
    (h : M.ecomplexity x ≠ ⊤) : ∃ p, M.Produces p x ∧ p.length = M.complexity x := by
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity h
  exact ⟨p, hp, ENat.natCast_inj.mp (hlen.trans (natCast_complexity h).symm)⟩

private theorem complexity_le_complexity_add' {α β : Type*} {M : DescriptionMethod α}
    {N : DescriptionMethod β} {w : α} {z : β} {c : ℕ} (hz : N.ecomplexity z ≠ ⊤)
    (h : ∀ q, N.Produces q z → M.ecomplexity w ≤ q.length + c) :
    M.complexity w ≤ N.complexity z + c := by
  obtain ⟨q, hq, hlen⟩ := exists_length_eq_complexity' hz
  rw [← hlen]
  exact complexity_le_of_ecomplexity_le' (mod_cast h q hq)

private theorem four_mul_size_le_add_sixteen (n : ℕ) : 4 * n.size ≤ n + 16 := by
  by_cases h : n.size ≤ 4
  · omega
  · have hge : 5 ≤ n.size := by omega
    have hpow : 2 ^ (n.size - 1) ≤ n := Nat.le_of_not_lt fun hlt ↦ by
      have := Nat.size_le.mpr hlt
      omega
    have hlin : ∀ s : ℕ, 5 ≤ s → 4 * s ≤ 2 ^ (s - 1) + 16 := by
      intro s hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hk := ih (by omega)
        have h2 : 2 ^ (k + 1 + 5 - 1) = 2 * 2 ^ (k + 5 - 1) := by
          rw [show k + 1 + 5 - 1 = (k + 5 - 1) + 1 by omega, pow_succ']
        have hpos : 16 ≤ 2 ^ (k + 5 - 1) := by
          have : 4 ≤ k + 5 - 1 := by omega
          exact (by norm_num : 16 = 2 ^ 4).le.trans (Nat.pow_le_pow_right (by omega) this)
        omega
    exact (hlin n.size hge).trans (by omega)

private theorem two_mul_size_le_add_four (n : ℕ) : 2 * n.size ≤ n + 4 := by
  have := four_mul_size_le_add_sixteen n
  by_cases h : n ≤ 8
  · interval_cases n <;> decide
  · omega

private theorem length_selfDelimitingCode_le (b : List Bool) :
    (selfDelimitingCode b).length ≤ b.length + 2 * b.length.size + 1 := by
  simp [selfDelimitingCode, Nat.size_eq_bits_len]
  omega

private theorem foldr_bit_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [Nat.bits_append_bit m b (fun hm ↦ by cases b <;> simp_all), List.foldr_cons, ih]

/-! ### Conditional exact chain rule (Theorem `theorem:chain_rule`) -/

private def firstPrefixMatch (r : List Bool) (L : List (List Bool × ℕ)) :
    Option (List Bool × ℕ) :=
  L.foldr (fun px acc ↦ if px.1 <+: r then some px else acc) Option.none

private theorem primrec₂_firstPrefixMatch : Primrec₂ firstPrefixMatch := by
  have hh : Primrec₂ fun (rL : List Bool × List (List Bool × ℕ))
      (p : (List Bool × ℕ) × Option (List Bool × ℕ)) ↦
      if p.1.1 <+: rL.1 then some p.1 else p.2 := by
    have hp : PrimrecPred fun arg : (List Bool × List (List Bool × ℕ)) ×
        ((List Bool × ℕ) × Option (List Bool × ℕ)) ↦
        arg.2.1.1 <+: arg.1.1 :=
      Primrec.list_isPrefix.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    exact Primrec₂.mk <| Primrec.ite hp
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <| (Primrec.list_foldr Primrec.snd (Primrec.const Option.none) hh).of_eq
    fun _ ↦ rfl

private theorem firstPrefixMatch_eq_find? (r : List Bool) (L : List (List Bool × ℕ)) :
    firstPrefixMatch r L = L.find? fun px ↦ px.1 <+: r := by
  dsimp only [firstPrefixMatch]
  induction L with
  | nil => rfl
  | cons hd tl ih => by_cases h : hd.1 <+: r <;> simp [h, ih]

private theorem firstPrefixMatch_append_of_some {r : List Bool}
    {L₁ L₂ : List (List Bool × ℕ)} {px : List Bool × ℕ}
    (h : firstPrefixMatch r L₁ = some px) :
    firstPrefixMatch r (L₁ ++ L₂) = some px := by
  rw [firstPrefixMatch_eq_find?] at h ⊢
  rw [List.find?_append, h, Option.some_or]

private theorem firstPrefixMatch_spec {r : List Bool} {L : List (List Bool × ℕ)}
    {px : List Bool × ℕ} (h : firstPrefixMatch r L = some px) :
    px ∈ L ∧ px.1 <+: r := by
  rw [firstPrefixMatch_eq_find?] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem exists_firstPrefixMatch_of_mem {r : List Bool} {L : List (List Bool × ℕ)}
    {px : List Bool × ℕ} (hmem : px ∈ L) (hp : px.1 <+: r) :
    ∃ px', firstPrefixMatch r L = some px' := by
  rw [firstPrefixMatch_eq_find?, ← Option.isSome_iff_exists, List.find?_isSome]
  exact ⟨px, hmem, decide_eq_true hp⟩

private theorem isPrefixFree_eq_of_prefix {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) {p₁ p₂ r : List Bool} {x₁ x₂ : α} (h₁ : M.Produces p₁ x₁)
    (h₂ : M.Produces p₂ x₂) (hp₁ : p₁ <+: r) (hp₂ : p₂ <+: r) : p₁ = p₂ :=
  (List.prefix_or_prefix_of_prefix hp₁ hp₂).elim (hM p₁ ⟨x₁, h₁⟩ p₂ ⟨x₂, h₂⟩)
    fun h ↦ (hM p₂ ⟨x₂, h₂⟩ p₁ ⟨x₁, h₁⟩ h).symm

private def condChainSuffix (kxn : ℕ) (tail : List Bool) : Option ℕ :=
  (parseCodeHeader tail).bind fun cp ↦
    ((prefixAccepted (cp.1.curry kxn.unpair.1) kxn.unpair.2.unpair.2).lookup cp.2).map fun y ↦
      Nat.pair kxn.unpair.2.unpair.1 y

private theorem primrec₂_condChainSuffix : Primrec₂ condChainSuffix := by
  have hparse : Primrec fun arg : ℕ × List Bool ↦ parseCodeHeader arg.2 :=
    primrec_parseCodeHeader.comp Primrec.snd
  have hk : Primrec fun arg : (ℕ × List Bool) × (Code × List Bool) ↦ arg.1.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hx : Primrec fun arg : (ℕ × List Bool) × (Code × List Bool) ↦ arg.1.1.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))
  have hn : Primrec fun arg : (ℕ × List Bool) × (Code × List Bool) ↦ arg.1.1.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))
  have hlook : Primrec fun arg : (ℕ × List Bool) × (Code × List Bool) ↦
      (prefixAccepted (arg.2.1.curry arg.1.1.unpair.1) arg.1.1.unpair.2.unpair.2).lookup arg.2.2 :=
    primrec₂_prefixAccepted_lookup.comp
      (Primrec.pair (Code.primrec₂_curry.comp (Primrec.fst.comp Primrec.snd) hk)
        (Primrec.snd.comp Primrec.snd))
      hn
  have hmap : Primrec₂ fun (arg : ℕ × List Bool) (cp : Code × List Bool) ↦
      ((prefixAccepted (cp.1.curry arg.1.unpair.1) arg.1.unpair.2.unpair.2).lookup cp.2).map
        fun y ↦ Nat.pair arg.1.unpair.2.unpair.1 y :=
    Primrec₂.mk <| Primrec.option_map hlook
      (Primrec₂.natPair.comp (hx.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk <| (Primrec.option_bind hparse hmap).of_eq fun _ ↦ rfl

private def condChainPairStep (key : ℕ → List Bool × ℕ → ℕ) (z : ℕ) (r : List Bool)
    (n : ℕ) : Option ℕ :=
  (firstPrefixMatch r (condPrefixTable z n)).bind fun px ↦
    condChainSuffix (Nat.pair (key z px) (Nat.pair px.2 n)) (r.drop px.1.length)

private theorem primrec_condChainPairStep {key : ℕ → List Bool × ℕ → ℕ}
    (hkey : Primrec₂ key) :
    Primrec fun arg : (ℕ × List Bool) × ℕ ↦ condChainPairStep key arg.1.1 arg.1.2 arg.2 := by
  have hmatch : Primrec fun arg : (ℕ × List Bool) × ℕ ↦
      firstPrefixMatch arg.1.2 (condPrefixTable arg.1.1 arg.2) :=
    primrec₂_firstPrefixMatch.comp (Primrec.snd.comp Primrec.fst)
      (primrec₂_condPrefixTable.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hinner : Primrec₂ fun (arg : (ℕ × List Bool) × ℕ) (px : List Bool × ℕ) ↦
      condChainSuffix (Nat.pair (key arg.1.1 px) (Nat.pair px.2 arg.2))
        (arg.1.2.drop px.1.length) :=
    Primrec₂.mk <| primrec₂_condChainSuffix.comp
      (Primrec₂.natPair.comp
        (hkey.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_drop.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact (Primrec.option_bind hmatch hinner).of_eq fun _ ↦ rfl

private theorem exists_complexity_condUniversalPrefix_pair_le_add_key
    {key : ℕ → List Bool × ℕ → ℕ} (hkey : Primrec₂ key) :
    ∃ c : ℕ, ∀ (z : ℕ) (p : List Bool) (x y : ℕ), (condUniversalPrefix z).Produces p x →
      (condUniversalPrefix z).complexity (Nat.pair x y) ≤
        p.length + (condUniversalPrefix (key z (p, x))).complexity y + c := by
  let evalChain : ℕ → List Bool →. ℕ := fun z r ↦ Nat.rfindOpt (condChainPairStep key z r)
  have hevalChain : Partrec₂ evalChain :=
    Partrec.rfindOpt (primrec_condChainPairStep hkey).to_comp
  have hmono : ∀ {z : ℕ} {r : List Bool} {w m n : ℕ}, m ≤ n →
      w ∈ condChainPairStep key z r m → w ∈ condChainPairStep key z r n := by
    intro z r w m n hmn hw
    simp only [condChainPairStep, condChainSuffix, Nat.unpair_pair, Option.mem_def,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw ⊢
    obtain ⟨px, hm, ⟨cp, hcp, y, hy, rfl⟩⟩ := hw
    obtain ⟨tail, htail⟩ := condPrefixTable_prefix z hmn
    exact ⟨px, htail ▸ firstPrefixMatch_append_of_some hm, cp, hcp, y,
      lookup_prefixAccepted_mono hmn hy, rfl⟩
  have hspec : ∀ {z : ℕ} {r : List Bool} {w : ℕ}, w ∈ evalChain z r →
      ∃ p x y, p <+: r ∧ (condUniversalPrefix z).Produces p x ∧
        (condUniversalPrefix (key z (p, x))).Produces (r.drop p.length) y := by
    intro z r w hw
    obtain ⟨n, hn⟩ := (Nat.rfindOpt_mono (hmono (z := z) (r := r))).mp hw
    simp only [condChainPairStep, condChainSuffix, Nat.unpair_pair, Option.mem_def,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨⟨p, x⟩, hm, ⟨c, q⟩, hcp, y, hy, rfl⟩ := hn
    obtain ⟨hmem, hp⟩ := firstPrefixMatch_spec hm
    exact ⟨p, x, y, hp, mem_condPrefixTable_produces hmem, condUniversalPrefix_produces_iff.mpr
      ⟨c, q, hcp, ofPrefixCode_produces_iff.mpr ⟨n, mem_prefixAccepted_iff_lookup.mpr hy⟩⟩⟩
  have hpf : ∀ z : ℕ, InformationTheory.IsPrefixFree {r | (evalChain z r).Dom} := by
    intro z r₁ h₁ r₂ h₂ hpref
    obtain ⟨w₁, hw₁⟩ := Part.dom_iff_mem.mp h₁
    obtain ⟨w₂, hw₂⟩ := Part.dom_iff_mem.mp h₂
    obtain ⟨p₁, x₁, y₁, hp₁, hx₁, hy₁⟩ := hspec hw₁
    obtain ⟨p₂, x₂, y₂, hp₂, hx₂, hy₂⟩ := hspec hw₂
    obtain rfl := isPrefixFree_eq_of_prefix (isPrefixFree_condUniversalPrefix z)
      hx₁ hx₂ (hp₁.trans hpref) hp₂
    obtain rfl := hx₁.unique hx₂
    have hdrop := isPrefixFree_condUniversalPrefix (key z (p₁, x₁)) _ ⟨y₁, hy₁⟩ _ ⟨y₂, hy₂⟩
      (hpref.drop p₁.length)
    obtain ⟨t₁, rfl⟩ := hp₁
    obtain ⟨t₂, rfl⟩ := hp₂
    rw [List.drop_left, List.drop_left] at hdrop
    rw [hdrop]
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ hevalChain hpf
  refine ⟨c, fun z p x y hp ↦ ?_⟩
  suffices h : (condUniversalPrefix z).complexity (Nat.pair x y) ≤
      (condUniversalPrefix (key z (p, x))).complexity y + (p.length + c) by omega
  refine complexity_le_complexity_add' (ecomplexity_condUniversalPrefix_ne_top _ y) fun q hq ↦ ?_
  obtain ⟨n₁, hn₁⟩ := produces_iff_exists_mem_condPrefixTable.mp hp
  obtain ⟨c₀, q₀, hcp₀, hq₀⟩ := condUniversalPrefix_produces_iff.mp hq
  obtain ⟨n₂, hn₂⟩ := ofPrefixCode_produces_iff.mp hq₀
  let n := max n₁ n₂
  have hn₁' : (p, x) ∈ condPrefixTable z n :=
    (condPrefixTable_prefix z (le_max_left n₁ n₂)).subset hn₁
  obtain ⟨⟨p', x'⟩, hmatch⟩ := exists_firstPrefixMatch_of_mem hn₁' (List.prefix_append p q)
  obtain ⟨hmem', hp'⟩ := firstPrefixMatch_spec hmatch
  have hx' : (condUniversalPrefix z).Produces p' x' := mem_condPrefixTable_produces hmem'
  obtain rfl : p = p' :=
    isPrefixFree_eq_of_prefix (isPrefixFree_condUniversalPrefix z) hp hx' (List.prefix_append p q)
      hp'
  obtain rfl : x = x' := hp.unique hx'
  have hstep : Nat.pair x y ∈ condChainPairStep key z (p ++ q) n := by
    simp only [condChainPairStep, condChainSuffix, Nat.unpair_pair, hmatch, Option.bind_some,
      List.drop_left, hcp₀, Option.mem_def, Option.map_eq_some_iff]
    exact ⟨y, mem_prefixAccepted_iff_lookup.mp
      ((prefixAccepted_prefix (c₀.curry (key z (p, x))) (le_max_right n₁ n₂)).subset hn₂), rfl⟩
  have hev := hc z (p ++ q) (Nat.pair x y)
    ((Nat.rfindOpt_mono (hmono (z := z) (r := p ++ q))).mpr ⟨n, hstep⟩)
  rw [List.length_append] at hev
  exact hev.trans_eq (by push_cast; ring)

/-- Easy direction of the conditional prefix-free chain rule:
`K(x, y | z) ≤ K(x | z) + K(y | x, K(x | z), z) + c`. -/
theorem exists_complexity_condUniversalPrefix_pair_le_add_pair :
    ∃ c : ℕ, ∀ x y z : ℕ,
      (condUniversalPrefix z).complexity (Nat.pair x y) ≤
        (condUniversalPrefix z).complexity x +
          (condUniversalPrefix
            (Nat.pair (Nat.pair x ((condUniversalPrefix z).complexity x)) z)).complexity y + c := by
  have hkey : Primrec₂ fun (z : ℕ) (px : List Bool × ℕ) ↦
      Nat.pair (Nat.pair px.2 px.1.length) z :=
    Primrec₂.mk <| Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      Primrec.fst
  obtain ⟨c, hc⟩ := exists_complexity_condUniversalPrefix_pair_le_add_key hkey
  refine ⟨c, fun x y z ↦ ?_⟩
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity' (ecomplexity_condUniversalPrefix_ne_top z x)
  simpa [hlen] using hc z p x y hp

/-- Unindexed conditional prefix-free chain rule upper bound:
`K(x, y | z) ≤ K(x | z) + K(y | x, z) + c`. -/
theorem exists_complexity_condUniversalPrefix_pair_le_add :
    ∃ c : ℕ, ∀ x y z : ℕ,
      (condUniversalPrefix z).complexity (Nat.pair x y) ≤
        (condUniversalPrefix z).complexity x +
          (condUniversalPrefix (Nat.pair x z)).complexity y + c := by
  have hkey : Primrec₂ fun (z : ℕ) (px : List Bool × ℕ) ↦ Nat.pair px.2 z :=
    Primrec₂.mk <| Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  obtain ⟨c, hc⟩ := exists_complexity_condUniversalPrefix_pair_le_add_key hkey
  refine ⟨c, fun x y z ↦ ?_⟩
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity' (ecomplexity_condUniversalPrefix_ne_top z x)
  simpa [hlen] using hc z p x y hp

private theorem sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {x₁ x₂ : α} (hx : x₁ = x₂) {b : β} {h₁ : P x₁ b} {h₂ : P x₂ b} :
    (⟨x₁, ⟨b, h₁⟩⟩ : (x : α) × {b // P x b}) = ⟨x₂, ⟨b, h₂⟩⟩ := by
  subst hx
  rfl

private noncomputable def condMarginalSigmaEquiv (z x : ℕ) :
    (y : ℕ) × {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)} ≃
      {p : List Bool //
        ∃ w, (condUniversalPrefix z).Produces p w ∧ decide (w.unpair.1 = x) = true} where
  toFun yp := ⟨yp.2.1, ⟨Nat.pair x yp.1, yp.2.2, by simp⟩⟩
  invFun p := ⟨p.2.choose.unpair.2, p.1, by
    set w := p.2.choose
    have hspec := p.2.choose_spec
    have hprod : (condUniversalPrefix z).Produces p.1 w := hspec.1
    have hx : w.unpair.1 = x := of_decide_eq_true hspec.2
    have hpair : Nat.pair x w.unpair.2 = w := by rw [← hx, Nat.pair_unpair]
    rwa [hpair]⟩
  left_inv yp := by
    rcases yp with ⟨y, ⟨p, hp⟩⟩
    have huniq :
        (⟨Nat.pair x y, hp, by simp⟩ :
          ∃ w, (condUniversalPrefix z).Produces p w ∧ decide (w.unpair.1 = x) = true).choose =
        Nat.pair x y :=
      (⟨Nat.pair x y, hp, by simp⟩ :
        ∃ w, (condUniversalPrefix z).Produces p w ∧
          decide (w.unpair.1 = x) = true).choose_spec.1.unique hp
    have hy : (⟨Nat.pair x y, hp, by simp⟩ :
        ∃ w, (condUniversalPrefix z).Produces p w ∧
          decide (w.unpair.1 = x) = true).choose.unpair.2 = y := by
      rw [huniq, Nat.unpair_pair]
    exact sigma_subtype_ext (P := fun y p ↦ (condUniversalPrefix z).Produces p (Nat.pair x y)) hy
  right_inv _ := rfl

private theorem summable_condUniversalPrefix_produces_pair (z x : ℕ) :
    Summable fun yp : (y : ℕ) ×
        {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)} ↦
      (2 : ℝ)⁻¹ ^ yp.2.1.length := by
  let emb : {p : List Bool //
      ∃ w, (condUniversalPrefix z).Produces p w ∧ decide (w.unpair.1 = x) = true} →
      (condUniversalPrefix z).haltingSet :=
    fun p ↦ ⟨p.1, p.2.choose, p.2.choose_spec.1⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun q : (condUniversalPrefix z).haltingSet ↦ q.1) h)
  exact (Equiv.summable_iff (condMarginalSigmaEquiv z x)).mpr
    ((isPrefixFree_condUniversalPrefix z).summable_two_inv_pow_length.comp_injective hemb)

private theorem isCondLowerSemicomputable_condUniversalProb_marginal :
    IsCondLowerSemicomputable fun z x : ℕ ↦ ∑' y : ℕ, condUniversalProb z (Nat.pair x y) := by
  have hflt : Primrec₂ fun x w : ℕ ↦ decide (w.unpair.1 = x) :=
    Primrec₂.mk <| Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      Primrec.fst
  have hbase := isCondLowerSemicomputable_condUniversalPrefix_filtered hflt
  refine hbase.of_eq fun ⟨⟨z, x⟩, a, b⟩ ↦ ?_
  simp only [condUniversalProb_eq]
  have heq :
      (∑' p : {p : List Bool //
        ∃ w, (condUniversalPrefix z).Produces p w ∧ decide (w.unpair.1 = x) = true},
        (2 : ℝ)⁻¹ ^ p.1.length) =
      ∑' y : ℕ, (condUniversalPrefix z).universalProb (Nat.pair x y) := by
    calc (∑' p : {p : List Bool //
          ∃ w, (condUniversalPrefix z).Produces p w ∧ decide (w.unpair.1 = x) = true},
          (2 : ℝ)⁻¹ ^ p.1.length)
        = ∑' yp : (y : ℕ) × {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)},
            (2 : ℝ)⁻¹ ^ yp.2.1.length :=
          ((condMarginalSigmaEquiv z x).tsum_eq fun p ↦ (2 : ℝ)⁻¹ ^ p.1.length).symm
      _ = ∑' y : ℕ, (condUniversalPrefix z).universalProb (Nat.pair x y) :=
          (summable_condUniversalPrefix_produces_pair z x).tsum_sigma' fun _ ↦
            (isPrefixFree_condUniversalPrefix z).summable_universalProb_program _
  rw [heq]

private theorem exists_condMarginal_le_two_pow :
    ∃ c₁ : ℕ, ∀ z x : ℕ,
      ∑' y : ℕ, condUniversalProb z (Nat.pair x y) ≤
        (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ (condUniversalPrefix z).complexity x :=
  exists_le_two_pow_mul_condUniversalPrefix_of_isCondLowerSemicomputable
    (fun z _ ↦ tsum_nonneg fun _ ↦ condUniversalProb_nonneg z _)
    (fun z ↦ by
      simp only [condUniversalProb_eq]
      exact (isPrefixFree_condUniversalPrefix z).summable_universalProb_marginal)
    (fun z ↦ by
      simp only [condUniversalProb_eq]
      exact (isPrefixFree_condUniversalPrefix z).tsum_universalProb_pair_le_one)
    isCondLowerSemicomputable_condUniversalProb_marginal

private def condSymProgs (z x n : ℕ) : List (List Bool) :=
  (condPrefixTable z n).flatMap fun pw ↦ if pw.2.unpair.1 = x then [pw.1] else []

private def condSymReq (c₁ xkz i : ℕ) : Option (ℕ × ℕ) :=
  let x := xkz.unpair.1.unpair.1
  let k := xkz.unpair.1.unpair.2
  let z := xkz.unpair.2
  match condPrefixTableNew z i with
  | Option.none => Option.none
  | some (p, w) =>
    if w.unpair.1 = x ∧
        codeScaledSum (condSymProgs z x (i + 1)) * 2 ^ k ≤
          2 ^ (codeMaxLen (condSymProgs z x (i + 1)) + c₁) then
      some (p.length + c₁ - k, w.unpair.2)
    else Option.none

private theorem primrec_condSymProgs :
    Primrec fun arg : (ℕ × ℕ) × ℕ ↦ condSymProgs arg.1.1 arg.1.2 arg.2 := by
  have hel : Primrec₂ fun (arg : (ℕ × ℕ) × ℕ) (pw : List Bool × ℕ) ↦
      if pw.2.unpair.1 = arg.1.2 then [pw.1] else [] :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_flatMap
    (primrec₂_condPrefixTable.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) hel).of_eq
    fun _ ↦ rfl

private theorem primrec₂_condSymReq (c₁ : ℕ) : Primrec₂ (condSymReq c₁) := by
  have hbranch : Primrec₂ fun (xkzi : ℕ × ℕ) (pw : List Bool × ℕ) ↦
      let x := xkzi.1.unpair.1.unpair.1
      let k := xkzi.1.unpair.1.unpair.2
      let z := xkzi.1.unpair.2
      if pw.2.unpair.1 = x ∧
          codeScaledSum (condSymProgs z x (xkzi.2 + 1)) * 2 ^ k ≤
            2 ^ (codeMaxLen (condSymProgs z x (xkzi.2 + 1)) + c₁) then
        some (pw.1.length + c₁ - k, pw.2.unpair.2)
      else Option.none := by
    have hx : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.1.1.unpair.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))
    have hk : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.1.1.unpair.1.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))
    have hz : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.1.1.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
    have hi1 : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.1.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
    have hprogs : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
        condSymProgs arg.1.1.unpair.2 arg.1.1.unpair.1.unpair.1 (arg.1.2 + 1) :=
      primrec_condSymProgs.comp (Primrec.pair (Primrec.pair hz hx) hi1)
    have hp1 : PrimrecPred fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
        arg.2.2.unpair.1 = arg.1.1.unpair.1.unpair.1 :=
      Primrec.eq.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))) hx
    have hp2 : PrimrecPred fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
        codeScaledSum (condSymProgs arg.1.1.unpair.2 arg.1.1.unpair.1.unpair.1 (arg.1.2 + 1)) *
            2 ^ arg.1.1.unpair.1.unpair.2 ≤
          2 ^ (codeMaxLen (condSymProgs arg.1.1.unpair.2 arg.1.1.unpair.1.unpair.1 (arg.1.2 + 1)) +
            c₁) :=
      Primrec.nat_le.comp
        (Primrec.nat_mul.comp (primrec_codeScaledSum.comp hprogs) (primrec_two_pow.comp hk))
        (primrec_two_pow.comp
          (Primrec.nat_add.comp (primrec_codeMaxLen.comp hprogs) (Primrec.const c₁)))
    have hsome : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
        some (arg.2.1.length + c₁ - arg.1.1.unpair.1.unpair.2, arg.2.2.unpair.2) :=
      Primrec.option_some.comp <| Primrec.pair
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.const c₁))
          hk)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
    exact Primrec₂.mk <| Primrec.ite (hp1.and hp2) hsome (Primrec.const Option.none)
  have hnew : Primrec fun xkzi : ℕ × ℕ ↦ condPrefixTableNew xkzi.1.unpair.2 xkzi.2 :=
    primrec₂_condPrefixTableNew.comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
  exact Primrec₂.mk <| (Primrec.option_casesOn hnew (Primrec.const Option.none) hbranch).of_eq
    fun arg ↦ by
      dsimp only [condSymReq]
      cases condPrefixTableNew arg.1.unpair.2 arg.2 <;> rfl

private theorem condSymProgs_eq_map_filter (z x n : ℕ) :
    condSymProgs z x n =
      ((condPrefixTable z n).filter fun pw ↦ pw.2.unpair.1 = x).map Prod.fst := by
  rw [condSymProgs]
  induction condPrefixTable z n with
  | nil => rfl
  | cons hd tl ih => by_cases h : hd.2.unpair.1 = x <;> simp [h, ih]

private theorem mem_condSymProgs_iff {z x n : ℕ} {q : List Bool} :
    q ∈ condSymProgs z x n ↔ ∃ w, (q, w) ∈ condPrefixTable z n ∧ w.unpair.1 = x := by
  simp [condSymProgs_eq_map_filter]

private theorem nodup_condSymProgs (z x n : ℕ) : (condSymProgs z x n).Nodup := by
  rw [condSymProgs_eq_map_filter]
  exact (nodup_map_fst_condPrefixTable z n).sublist (List.filter_sublist.map Prod.fst)

private theorem sum_condSymProgs_le_of_scaled {c₁ z x k n : ℕ}
    (h : codeScaledSum (condSymProgs z x n) * 2 ^ k ≤
      2 ^ (codeMaxLen (condSymProgs z x n) + c₁)) :
    ∑ q ∈ (condSymProgs z x n).toFinset, (2 : ℝ)⁻¹ ^ q.length ≤
      (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ k := by
  have hreal : ((codeScaledSum (condSymProgs z x n) : ℕ) : ℝ) * (2 : ℝ) ^ k ≤
      (2 : ℝ) ^ (codeMaxLen (condSymProgs z x n) + c₁) := mod_cast h
  rw [natCast_codeScaledSum,
    ← List.sum_toFinset (fun q : List Bool ↦ (2 : ℝ)⁻¹ ^ q.length) (nodup_condSymProgs z x n),
    mul_right_comm, pow_add, mul_comm ((2 : ℝ) ^ codeMaxLen (condSymProgs z x n))] at hreal
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right hreal (by positivity)

private theorem condSymScaled_mul_le_of_marginal {c₁ z x n : ℕ}
    (hmarg : ∑' y : ℕ, condUniversalProb z (Nat.pair x y) ≤
      (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ (condUniversalPrefix z).complexity x) :
    codeScaledSum (condSymProgs z x n) * 2 ^ (condUniversalPrefix z).complexity x ≤
      2 ^ (codeMaxLen (condSymProgs z x n) + c₁) := by
  classical
  let T := (condSymProgs z x n).toFinset
  have hT : ∀ q ∈ T, ∃ w, (condUniversalPrefix z).Produces q w ∧ w.unpair.1 = x := fun q hq ↦ by
    obtain ⟨w, hw, hwx⟩ := mem_condSymProgs_iff.mp (List.mem_toFinset.mp hq)
    exact ⟨w, mem_condPrefixTable_produces hw, hwx⟩
  let emb : {q : List Bool // q ∈ T} →
      (y : ℕ) × {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)} := fun q ↦
    let w := (hT q.1 q.2).choose
    ⟨w.unpair.2, q.1, by
      obtain ⟨hp, hx⟩ := (hT q.1 q.2).choose_spec
      rwa [show Nat.pair x w.unpair.2 = w by rw [← hx, Nat.pair_unpair]]⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg (fun u : (y : ℕ) ×
      {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)} ↦ u.2.1) hab)
  let F := T.attach.map ⟨emb, hemb⟩
  have hs := summable_condUniversalPrefix_produces_pair z x
  have htsum : ∑' u : (y : ℕ) ×
      {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)},
      (2 : ℝ)⁻¹ ^ u.2.1.length = ∑' y : ℕ, condUniversalProb z (Nat.pair x y) := by
    simp only [condUniversalProb_eq]
    exact hs.tsum_sigma' fun _ ↦
      (isPrefixFree_condUniversalPrefix z).summable_universalProb_program _
  have hsum_F : ∑ q ∈ T, (2 : ℝ)⁻¹ ^ q.length = ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.2.1.length := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach T fun q ↦ (2 : ℝ)⁻¹ ^ q.length).symm
  have hsum_le : ∑ q ∈ T, (2 : ℝ)⁻¹ ^ q.length ≤
      (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ (condUniversalPrefix z).complexity x := by
    calc ∑ q ∈ T, (2 : ℝ)⁻¹ ^ q.length
        = ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.2.1.length := hsum_F
      _ ≤ ∑' u : (y : ℕ) × {p : List Bool // (condUniversalPrefix z).Produces p (Nat.pair x y)},
            (2 : ℝ)⁻¹ ^ u.2.1.length := hs.sum_le_tsum F fun _ _ ↦ by positivity
      _ = ∑' y : ℕ, condUniversalProb z (Nat.pair x y) := htsum
      _ ≤ (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ (condUniversalPrefix z).complexity x := hmarg
  have hreal : ((codeScaledSum (condSymProgs z x n) *
      2 ^ (condUniversalPrefix z).complexity x : ℕ) : ℝ) ≤
      ((2 ^ (codeMaxLen (condSymProgs z x n) + c₁) : ℕ) : ℝ) := by
    push_cast
    rw [natCast_codeScaledSum,
      ← List.sum_toFinset (fun q : List Bool ↦ (2 : ℝ)⁻¹ ^ q.length) (nodup_condSymProgs z x n),
      pow_add]
    calc (∑ q ∈ T, (2 : ℝ)⁻¹ ^ q.length) * (2 : ℝ) ^ codeMaxLen (condSymProgs z x n) *
          (2 : ℝ) ^ (condUniversalPrefix z).complexity x
        ≤ ((2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ (condUniversalPrefix z).complexity x) *
            (2 : ℝ) ^ codeMaxLen (condSymProgs z x n) *
            (2 : ℝ) ^ (condUniversalPrefix z).complexity x := by gcongr
      _ = (2 : ℝ) ^ codeMaxLen (condSymProgs z x n) * (2 : ℝ) ^ c₁ *
            (((2 : ℝ)⁻¹ * (2 : ℝ)) ^ (condUniversalPrefix z).complexity x) := by
          rw [mul_pow]; ring
      _ = (2 : ℝ) ^ codeMaxLen (condSymProgs z x n) * (2 : ℝ) ^ c₁ := by
          rw [inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
  exact_mod_cast hreal

private theorem condSymReq_sum_le_one (c₁ xkz n : ℕ) :
    ∑ i ∈ Finset.range n,
      (match condSymReq c₁ xkz i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤
        1 := by
  classical
  set x := xkz.unpair.1.unpair.1
  set k := xkz.unpair.1.unpair.2
  set z := xkz.unpair.2
  let f (i : ℕ) : ℝ :=
    match condSymReq c₁ xkz i with | Option.none => 0 | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ
  let I := (Finset.range n).filter fun i ↦ (condSymReq c₁ xkz i).isSome
  change ∑ i ∈ Finset.range n, f i ≤ 1
  have hsum_I : ∑ i ∈ Finset.range n, f i = ∑ i ∈ I, f i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [f]; cases condSymReq c₁ xkz i <;> simp
  rw [hsum_I]
  rcases I.eq_empty_or_nonempty with hI | hne
  · simp [hI]
  have hsym {i : ℕ} (hi : i ∈ I) : ∃ p w, condPrefixTableNew z i = some (p, w) ∧
      w.unpair.1 = x ∧
      codeScaledSum (condSymProgs z x (i + 1)) * 2 ^ k ≤
        2 ^ (codeMaxLen (condSymProgs z x (i + 1)) + c₁) ∧
      f i = (2 : ℝ)⁻¹ ^ (p.length + c₁ - k) := by
    obtain ⟨⟨ℓ, y⟩, hseq⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    have hseq' := hseq
    dsimp only [condSymReq] at hseq'
    rcases hpt : condPrefixTableNew z i with _ | ⟨p, w⟩
    · simp [z, hpt] at hseq'
    · simp only [z, hpt] at hseq'
      split_ifs at hseq' with hg
      obtain ⟨rfl, rfl⟩ := Option.some.inj hseq'
      exact ⟨p, w, rfl, hg.1, hg.2, by simp [f, hseq, k]⟩
  let i₀ := I.max' hne
  obtain ⟨_, _, _, _, hi₀_guard, _⟩ := hsym (Finset.max'_mem I hne)
  let prog (i : ℕ) : List Bool := ((condPrefixTableNew z i).map Prod.fst).getD []
  have hprog_mem {i : ℕ} (hi : i ∈ I) : prog i ∈ (condSymProgs z x (i₀ + 1)).toFinset := by
    obtain ⟨p, w, hpt, hwx, -, -⟩ := hsym hi
    have hmem : (p, w) ∈ condPrefixTable z (i + 1) := by
      simp [(condPrefixTableNew_eq_some_iff hpt).1]
    have hmem0 :=
      (condPrefixTable_prefix z (Nat.succ_le_succ (Finset.le_max' I i hi))).subset hmem
    simpa [prog, hpt] using List.mem_toFinset.mpr (mem_condSymProgs_iff.mpr ⟨w, hmem0, hwx⟩)
  have hinj : Set.InjOn prog I := fun i hi j hj hp ↦ by
    obtain ⟨pi, wi, hpti, -, -, -⟩ := hsym hi
    obtain ⟨pj, wj, hptj, -, -, -⟩ := hsym hj
    have hpeq : pi = pj := by simpa [prog, hpti, hptj] using hp
    subst hpeq
    have hti := condPrefixTableNew_eq_some_iff hpti
    have htj := condPrefixTableNew_eq_some_iff hptj
    have hmi : (pi, wi) ∈ condPrefixTable z (i + 1) := by simp [hti.1]
    have hmj : (pi, wj) ∈ condPrefixTable z (j + 1) := by simp [htj.1]
    obtain rfl : wi = wj :=
      (mem_condPrefixTable_produces hmi).unique (mem_condPrefixTable_produces hmj)
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact (htj.2 ((condPrefixTable_prefix z (Nat.succ_le_of_lt hlt)).subset hmi)).elim
    · rfl
    · exact (hti.2 ((condPrefixTable_prefix z (Nat.succ_le_of_lt hlt)).subset hmj)).elim
  have hterm {i : ℕ} (hi : i ∈ I) :
      f i ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ c₁ * (2 : ℝ)⁻¹ ^ (prog i).length := by
    obtain ⟨p, _, hpt, -, -, hfi⟩ := hsym hi
    have hprog : prog i = p := by simp [prog, hpt]
    have hsub : (2 : ℝ)⁻¹ ^ (p.length + c₁ - k) ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (p.length + c₁) := by
      calc (2 : ℝ)⁻¹ ^ (p.length + c₁ - k)
          = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (p.length + c₁ - k + k) := by
            rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
        _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (p.length + c₁) := by
            gcongr (2 : ℝ) ^ k * ?_
            exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    calc f i = (2 : ℝ)⁻¹ ^ (p.length + c₁ - k) := hfi
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (p.length + c₁) := hsub
      _ = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ c₁ * (2 : ℝ)⁻¹ ^ (prog i).length := by
          rw [hprog, pow_add]; ring
  calc ∑ i ∈ I, f i
      ≤ ∑ i ∈ I, (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ c₁ * (2 : ℝ)⁻¹ ^ (prog i).length :=
        Finset.sum_le_sum fun i hi ↦ hterm hi
    _ = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ c₁ * ∑ q ∈ I.image prog, (2 : ℝ)⁻¹ ^ q.length := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ c₁ *
          ∑ q ∈ (condSymProgs z x (i₀ + 1)).toFinset, (2 : ℝ)⁻¹ ^ q.length :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun i hi ↦ hprog_mem hi) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ c₁ * ((2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_left (sum_condSymProgs_le_of_scaled hi₀_guard) (by positivity)
    _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k * ((2 : ℝ)⁻¹ * (2 : ℝ)) ^ c₁ := by rw [mul_pow, mul_pow]; ring
    _ = 1 := by norm_num

/-- Hard direction of the conditional exact chain rule:
`K(x | z) + K(y | x, K(x | z), z) ≤ K(x, y | z) + c`. -/
theorem exists_complexity_condUniversalPrefix_add_le_pair :
    ∃ c : ℕ, ∀ x y z : ℕ,
      (condUniversalPrefix z).complexity x +
        (condUniversalPrefix
          (Nat.pair (Nat.pair x ((condUniversalPrefix z).complexity x)) z)).complexity y ≤
        (condUniversalPrefix z).complexity (Nat.pair x y) + c := by
  obtain ⟨c₁, hmarg⟩ := exists_condMarginal_le_two_pow
  obtain ⟨c_kc, hkc⟩ := condKraftChaitin_of_sum_le_one (primrec₂_condSymReq c₁).to_comp
    (condSymReq_sum_le_one c₁)
  obtain ⟨c_fst, hfst⟩ := exists_complexity_condUniversalPrefix_comp_le
    (φ := fun (_ : ℕ) (w : ℕ) ↦ w.unpair.1)
    ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp.to₂)
  refine ⟨c₁ + c_kc + c_fst, fun x y z ↦ ?_⟩
  obtain ⟨p, hp, hp_nat⟩ :=
    exists_length_eq_complexity' (ecomplexity_condUniversalPrefix_ne_top z (Nat.pair x y))
  obtain ⟨i, hi⟩ := exists_condPrefixTableNew_of_produces hp
  have hguard := condSymScaled_mul_le_of_marginal (n := i + 1) (hmarg z x)
  have hreq : condSymReq c₁ (Nat.pair (Nat.pair x ((condUniversalPrefix z).complexity x)) z) i =
      some (p.length + c₁ - (condUniversalPrefix z).complexity x, y) := by
    simp [condSymReq, hi, hguard]
  have hcond :
      (condUniversalPrefix
        (Nat.pair (Nat.pair x ((condUniversalPrefix z).complexity x)) z)).complexity y ≤
      p.length + c₁ - (condUniversalPrefix z).complexity x + c_kc :=
    complexity_le_of_ecomplexity_le' (mod_cast hkc _ i _ y hreq)
  rw [hp_nat] at hcond
  have hkx : (condUniversalPrefix z).complexity x ≤
      (condUniversalPrefix z).complexity (Nat.pair x y) + c_fst := by
    simpa using hfst z (Nat.pair x y)
  omega

/-- **Conditional Chain Rule** (`arXiv:2605.16261`, Theorem `theorem:chain_rule`):
`|K(x, y | z) - K(x | z) - K(y | x, K(x | z), z)| ≤ c` uniformly in `x, y, z`. -/
theorem exists_abs_complexity_condUniversalPrefix_pair_sub_le :
    ∃ c : ℕ, ∀ x y z : ℕ,
      |((condUniversalPrefix z).complexity (Nat.pair x y) : ℤ) -
        (condUniversalPrefix z).complexity x -
        (condUniversalPrefix
          (Nat.pair (Nat.pair x ((condUniversalPrefix z).complexity x)) z)).complexity y| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_pair_le_add_pair
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefix_add_le_pair
  refine ⟨max c₁ c₂, fun x y z ↦ ?_⟩
  have e₁ := h₁ x y z
  have e₂ := h₂ x y z
  rw [abs_le]
  constructor <;> omega

/-! ### Corollaries of the Conditional Chain Rule (`cor:ch`, `prop:self_sufficiency`) -/

/-- Monotonicity in the condition: `K(x | y, z) ≤ K(x | y) + c`. -/
theorem exists_complexity_condUniversalPrefix_pair_cond_le :
    ∃ c : ℕ, ∀ x y z : ℕ,
      (condUniversalPrefix (Nat.pair y z)).complexity x ≤
        (condUniversalPrefix y).complexity x + c := by
  obtain ⟨c, hc⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map
    (g := fun p : ℕ ↦ Part.some p.unpair.1)
    (Partrec.some.comp (Primrec.fst.comp Primrec.unpair).to_comp)
  exact ⟨c, fun x y z ↦ by simpa using hc (Nat.pair y z) y x (by simp)⟩

/-- Monotonicity in the target pair: `K(x | z) ≤ K(x, y | z) + c`. -/
theorem exists_complexity_condUniversalPrefix_le_pair :
    ∃ c : ℕ, ∀ x y z : ℕ,
      (condUniversalPrefix z).complexity x ≤
        (condUniversalPrefix z).complexity (Nat.pair x y) + c := by
  obtain ⟨c, hc⟩ := exists_complexity_condUniversalPrefix_comp_le
    (φ := fun (_ : ℕ) (w : ℕ) ↦ w.unpair.1)
    ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp.to₂)
  exact ⟨c, fun x y z ↦ by simpa using hc z (Nat.pair x y)⟩

/-- **Triangle inequality** (`arXiv:2605.16261`, Corollary `cor:ch`):
`K(y | z) ≤ K(x | z) + K(y | x) + c`. -/
theorem exists_complexity_condUniversalPrefix_triangle :
    ∃ c : ℕ, ∀ x y z : ℕ,
      (condUniversalPrefix z).complexity y ≤
        (condUniversalPrefix z).complexity x + (condUniversalPrefix x).complexity y + c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_comp_le
    (φ := fun (_ : ℕ) (w : ℕ) ↦ w.unpair.2)
    ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp.to₂)
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefix_pair_le_add
  obtain ⟨c₃, h₃⟩ := exists_complexity_condUniversalPrefix_pair_cond_le
  refine ⟨c₁ + c₂ + c₃, fun x y z ↦ ?_⟩
  have e₁ : (condUniversalPrefix z).complexity y ≤
      (condUniversalPrefix z).complexity (Nat.pair x y) + c₁ := by
    simpa using h₁ z (Nat.pair x y)
  have e₂ := h₂ x y z
  have e₃ := h₃ y x z
  omega

/-- **Complexity Self-Sufficiency** (`arXiv:2605.16261`, Proposition `prop:self_sufficiency`):
`|K(x, K(x | y) | y) - K(x | y)| ≤ c`. -/
theorem exists_abs_complexity_condUniversalPrefix_self_sufficiency :
    ∃ c : ℕ, ∀ x y : ℕ,
      |((condUniversalPrefix y).complexity
          (Nat.pair x ((condUniversalPrefix y).complexity x)) : ℤ) -
        (condUniversalPrefix y).complexity x| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_condUniversalPrefix_pair_sub_le
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefix_comp_le
    (φ := fun (u : ℕ) (_ : ℕ) ↦ u.unpair.1.unpair.2)
    ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp
      (Primrec.unpair.comp Primrec.fst)))).to_comp.to₂)
  obtain ⟨c₃, h₃⟩ := exists_complexity_condUniversalPrefix_self_le
  refine ⟨c₁ + c₂ + c₃, fun x y ↦ ?_⟩
  have e₁ := abs_le.mp (h₁ x ((condUniversalPrefix y).complexity x) y)
  have e₂ :
      (condUniversalPrefix
        (Nat.pair (Nat.pair x ((condUniversalPrefix y).complexity x)) y)).complexity
          ((condUniversalPrefix y).complexity x) ≤
      (condUniversalPrefix
        (Nat.pair (Nat.pair x ((condUniversalPrefix y).complexity x)) y)).complexity
          (Nat.pair (Nat.pair x ((condUniversalPrefix y).complexity x)) y) + c₂ := by
    simpa using h₂ (Nat.pair (Nat.pair x ((condUniversalPrefix y).complexity x)) y)
      (Nat.pair (Nat.pair x ((condUniversalPrefix y).complexity x)) y)
  have e₃ := h₃ (Nat.pair (Nat.pair x ((condUniversalPrefix y).complexity x)) y)
  rw [abs_le]
  constructor <;> omega

/-! ### Plain vs. Prefix relations (`prop:plain_prefix`, `cor:equivalence_bounds`, basic bounds) -/

/-- Plain conditional complexity is bounded above by prefix conditional complexity up to `O(1)`:
`C(x | y) ≤ K(x | y) + c`. -/
theorem exists_complexity_condUniversal_le_condUniversalPrefix :
    ∃ c : ℕ, ∀ x y : ℕ,
      (condUniversal y).complexity x ≤ (condUniversalPrefix y).complexity x + c := by
  obtain ⟨c, hc⟩ := isCondPartrec_condUniversalPrefix.exists_ecomplexity_condUniversal_le
  refine ⟨c, fun x y ↦ ?_⟩
  have h := hc y x
  rw [← natCast_complexity_condUniversal, ← natCast_complexity_condUniversalPrefix] at h
  exact_mod_cast h

/-- Conditional prefix complexity is bounded above by plain complexity plus `2 size(C(x | y)) + c`:
`K(x | y) ≤ C(x | y) + 2 * (C(x | y)).size + c`. -/
theorem exists_complexity_condUniversalPrefix_le_condUniversal_add_log :
    ∃ c : ℕ, ∀ x y : ℕ,
      (condUniversalPrefix y).complexity x ≤
        (condUniversal y).complexity x + 2 * ((condUniversal y).complexity x).size + c := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversal
  let decOpt : List Bool → Option (List Bool) := fun q ↦
    (decodeSelfDelimiting? q).bind fun bp ↦ if bp.2 = [] then some bp.1 else Option.none
  have hdecOpt : Primrec decOpt :=
    Primrec.option_bind primrec_decodeSelfDelimiting? <| Primrec₂.mk <|
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const Option.none)
  let dec : ℕ → List Bool →. ℕ := fun y q ↦
    ((decOpt q : Option (List Bool)) : Part (List Bool)).bind fun b ↦ evalC y b
  have hdec : Partrec₂ dec :=
    Partrec.bind (Computable.ofOption (hdecOpt.comp Primrec.snd).to_comp)
      (hevalC.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hdecOpt_eq {q b : List Bool} : decOpt q = some b ↔ selfDelimitingCode b = q := by
    simp only [decOpt, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨b', r⟩, hq, hr⟩
      split_ifs at hr with hnil
      cases hr
      subst hnil
      simpa using decodeSelfDelimiting?_eq_some_iff.mp hq
    · intro hq
      exact ⟨(b, []), decodeSelfDelimiting?_eq_some_iff.mpr (by simpa using hq), by simp⟩
  have hpf : ∀ y : ℕ, InformationTheory.IsPrefixFree {q | (dec y q).Dom} := by
    intro y q₁ h₁ q₂ h₂ hpref
    obtain ⟨x₁, hx₁⟩ := Part.dom_iff_mem.mp h₁
    obtain ⟨x₂, hx₂⟩ := Part.dom_iff_mem.mp h₂
    obtain ⟨b₁, hb₁, -⟩ := Part.mem_bind_iff.mp hx₁
    obtain ⟨b₂, hb₂, -⟩ := Part.mem_bind_iff.mp hx₂
    exact isPrefixFree_range_selfDelimitingCode q₁ ⟨b₁, hdecOpt_eq.mp (Part.mem_coe.mp hb₁)⟩
      q₂ ⟨b₂, hdecOpt_eq.mp (Part.mem_coe.mp hb₂)⟩ hpref
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ hdec hpf
  refine ⟨c + 1, fun x y ↦ ?_⟩
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity' (ecomplexity_condUniversal_ne_top y x)
  have hmem : x ∈ dec y (selfDelimitingCode p) :=
    Part.mem_bind_iff.mpr ⟨p, Part.mem_coe.mpr (hdecOpt_eq.mpr rfl), (hC y p x).mp hp⟩
  have hle : (condUniversalPrefix y).complexity x ≤ (selfDelimitingCode p).length + c :=
    complexity_le_of_ecomplexity_le' (mod_cast hc y (selfDelimitingCode p) x hmem)
  have hsd := length_selfDelimitingCode_le p
  rw [hlen] at hsd
  omega

/-- Self-delimiting upper bound for prefix complexity of natural numbers:
`K(n | y) ≤ 2 * n.size + c`. -/
theorem exists_complexity_condUniversalPrefix_nat_le :
    ∃ c : ℕ, ∀ y n : ℕ, (condUniversalPrefix y).complexity n ≤ 2 * n.size + c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_le
  let fOpt : List Bool → Option ℕ := fun q ↦
    (decodeSelfDelimiting? q).bind fun bp ↦
      if bp.2 = [] then some (bp.1.foldr Nat.bit 0) else Option.none
  have hfOpt : Primrec fOpt :=
    Primrec.option_bind primrec_decodeSelfDelimiting? <| Primrec₂.mk <|
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
        (Primrec.option_some.comp (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const Option.none)
  let f : List Bool →. ℕ := fun q ↦ (fOpt q : Option ℕ)
  have hf : Partrec f := Computable.ofOption hfOpt.to_comp
  have hfOpt_some {q : List Bool} {x : ℕ} (h : fOpt q = some x) :
      ∃ b, selfDelimitingCode b = q := by
    simp only [fOpt, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, r⟩, hq, hr⟩ := h
    split_ifs at hr with hnil
    subst hnil
    exact ⟨b, by simpa using decodeSelfDelimiting?_eq_some_iff.mp hq⟩
  have hpf : InformationTheory.IsPrefixFree {q | (f q).Dom} := by
    intro q₁ h₁ q₂ h₂ hpref
    obtain ⟨x₁, hx₁⟩ := Part.dom_iff_mem.mp h₁
    obtain ⟨x₂, hx₂⟩ := Part.dom_iff_mem.mp h₂
    exact isPrefixFree_range_selfDelimitingCode q₁ (hfOpt_some (Part.mem_coe.mp hx₁))
      q₂ (hfOpt_some (Part.mem_coe.mp hx₂)) hpref
  obtain ⟨c₂, hc₂⟩ := minorizesPrefixPartrec_universalPrefix f hf hpf
  refine ⟨c₁ + c₂ + 5, fun y n ↦ ?_⟩
  have hmem : n ∈ f (selfDelimitingCode n.bits) := by
    refine Part.mem_coe.mpr ?_
    simp [fOpt, decodeSelfDelimiting?_selfDelimitingCode]
  have hku : universalPrefix.complexity n ≤ (selfDelimitingCode n.bits).length + c₂ :=
    complexity_le_of_ecomplexity_le' (mod_cast hc₂ (selfDelimitingCode n.bits) n hmem)
  have hsd := length_selfDelimitingCode_le n.bits
  rw [Nat.size_eq_bits_len n] at hsd
  have hle_y := h₁ y n
  have hsz := two_mul_size_le_add_four n.size
  omega

/-- **Plain vs. Prefix** (upper direction): `K(x | C(x)) ≤ C(x) + c`. -/
theorem exists_complexity_condUniversalPrefix_complexity_le_universal :
    ∃ c : ℕ, ∀ x : ℕ,
      (condUniversalPrefix (universal.complexity x)).complexity x ≤ universal.complexity x + c := by
  obtain ⟨evalU, hevalU, hU⟩ := isPartrec_universal
  let guardLen : ℕ × List Bool → Option (List Bool) := fun kp ↦
    if kp.2.length = kp.1 then some kp.2 else Option.none
  have hguardLen : Primrec guardLen :=
    Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const Option.none)
  let f : ℕ → List Bool →. ℕ := fun k p ↦
    ((guardLen (k, p) : Option (List Bool)) : Part (List Bool)).bind evalU
  have hf : Partrec₂ f :=
    Partrec.bind (Computable.ofOption hguardLen.to_comp) (hevalU.comp Computable.snd)
  have hpf : ∀ k : ℕ, InformationTheory.IsPrefixFree {p | (f k p).Dom} := by
    intro k p₁ h₁ p₂ h₂ hpref
    obtain ⟨x₁, hx₁⟩ := Part.dom_iff_mem.mp h₁
    obtain ⟨x₂, hx₂⟩ := Part.dom_iff_mem.mp h₂
    obtain ⟨q₁, hq₁, -⟩ := Part.mem_bind_iff.mp hx₁
    obtain ⟨q₂, hq₂, -⟩ := Part.mem_bind_iff.mp hx₂
    have hl1 : p₁.length = k := by
      have hg := Part.mem_coe.mp hq₁
      dsimp only [guardLen] at hg
      split_ifs at hg with h
      · exact h
      · simp at hg
    have hl2 : p₂.length = k := by
      have hg := Part.mem_coe.mp hq₂
      dsimp only [guardLen] at hg
      split_ifs at hg with h
      · exact h
      · simp at hg
    exact hpref.eq_of_length (hl1.trans hl2.symm)
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ hf hpf
  refine ⟨c, fun x ↦ ?_⟩
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity' (ecomplexity_universal_ne_top x)
  have hmem : x ∈ f (universal.complexity x) p :=
    Part.mem_bind_iff.mpr ⟨p, Part.mem_coe.mpr (by simp [guardLen, hlen]), (hU p x).mp hp⟩
  have hle : (condUniversalPrefix (universal.complexity x)).complexity x ≤ p.length + c :=
    complexity_le_of_ecomplexity_le' (mod_cast hc (universal.complexity x) p x hmem)
  omega

/-- **Plain vs. Prefix** (`arXiv:2605.16261`, Proposition `prop:plain_prefix`,
Shen–Uspensky–Vereshchagin Theorem 72): `|C(x) - K(x | C(x))| ≤ c`. -/
theorem exists_abs_complexity_universal_sub_condUniversalPrefix_le :
    ∃ c : ℕ, ∀ x : ℕ,
      |(universal.complexity x : ℤ) -
        (condUniversalPrefix (universal.complexity x)).complexity x| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_complexity_le_universal
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversalPrefix
  let dPlain : List Bool →. ℕ := fun q ↦
    ((decodeSelfDelimiting? q : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun bp ↦ evalC (bp.2.length + bp.1.foldr Nat.bit 0 - c₁) bp.2
  have hdPlain : Partrec dPlain := by
    have hopt : Partrec fun q : List Bool ↦
        ((decodeSelfDelimiting? q : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hk : Computable fun arg : List Bool × (List Bool × List Bool) ↦
        arg.2.2.length + arg.2.1.foldr Nat.bit 0 - c₁ :=
      (Primrec.nat_sub.comp
        (Primrec.nat_add.comp
          (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const c₁)).to_comp
    exact Partrec.bind hopt (hevalC.comp hk (Computable.snd.comp Computable.snd))
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_universal_le_of_partrec hdPlain
  let C := 2 * (c₁ + c₂ + 5) + 16
  refine ⟨max c₁ C, fun x ↦ ?_⟩
  set k := universal.complexity x
  set l := (condUniversalPrefix k).complexity x
  have hlk : l ≤ k + c₁ := h₁ x
  set δ := k + c₁ - l
  obtain ⟨p, hp, hplen⟩ := exists_length_eq_complexity' (ecomplexity_condUniversalPrefix_ne_top k x)
  have hmem : x ∈ dPlain (selfDelimitingCode δ.bits ++ p) := by
    refine Part.mem_bind_iff.mpr ⟨(δ.bits, p), ?_, ?_⟩
    · exact Part.mem_coe.mpr (decodeSelfDelimiting?_selfDelimitingCode_append δ.bits p)
    · have hk_eq : p.length + δ.bits.foldr Nat.bit 0 - c₁ = k := by
        rw [hplen, foldr_bit_bits]; omega
      rw [hk_eq]
      exact (hC k p x).mp hp
  have hkle : k ≤ (selfDelimitingCode δ.bits ++ p).length + c₂ :=
    complexity_le_of_ecomplexity_le' (mod_cast hc₂ _ x hmem)
  have hsd := length_selfDelimitingCode_le δ.bits
  rw [Nat.size_eq_bits_len δ] at hsd
  have hsz := two_mul_size_le_add_four δ.size
  have h4 := four_mul_size_le_add_sixteen δ
  have hδ_le : δ ≤ C := by
    rw [List.length_append] at hkle
    dsimp only [C]
    omega
  rw [abs_le]
  constructor <;> omega

/-- **Equivalence of Bounds, Item 1** (`arXiv:2605.16261`, Corollary `cor:equivalence_bounds`):
if `C(x) ≤ q`, then `K(x | q) ≤ q + c`. -/
theorem exists_complexity_condUniversalPrefix_le_of_universal_le :
    ∃ c : ℕ, ∀ x q : ℕ, universal.complexity x ≤ q →
      (condUniversalPrefix q).complexity x ≤ q + c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_triangle
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefix_complexity_le_universal
  obtain ⟨c₃, h₃⟩ := exists_complexity_condUniversalPrefix_comp_le
    (φ := fun (q δ : ℕ) ↦ q - δ)
    Primrec.nat_sub.to_comp.to₂
  obtain ⟨c₄, h₄⟩ := exists_complexity_condUniversalPrefix_nat_le
  refine ⟨c₁ + c₂ + c₃ + c₄ + 4, fun x q hxq ↦ ?_⟩
  set k := universal.complexity x
  set δ := q - k
  have hk_eq : q - δ = k := by omega
  have e₁ := h₁ k x q
  have e₂ : (condUniversalPrefix k).complexity x ≤ k + c₂ := h₂ x
  have e₃ : (condUniversalPrefix q).complexity k ≤ (condUniversalPrefix q).complexity δ + c₃ := by
    simpa [hk_eq] using h₃ q δ
  have e₄ := h₄ q δ
  have hsz := two_mul_size_le_add_four δ
  omega

/-- **Equivalence of Bounds, Item 2** (`arXiv:2605.16261`, Corollary `cor:equivalence_bounds`):
if `K(x | q) ≤ q`, then `C(x) ≤ q + c`. -/
theorem exists_complexity_universal_le_of_condUniversalPrefix_le :
    ∃ c : ℕ, ∀ x q : ℕ, (condUniversalPrefix q).complexity x ≤ q →
      universal.complexity x ≤ q + c := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversalPrefix
  let dPlain : List Bool →. ℕ := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun bp ↦ evalC (bp.2.length + bp.1.foldr Nat.bit 0) bp.2
  have hdPlain : Partrec dPlain := by
    have hopt : Partrec fun r : List Bool ↦
        ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hq : Computable fun arg : List Bool × (List Bool × List Bool) ↦
        arg.2.2.length + arg.2.1.foldr Nat.bit 0 :=
      (Primrec.nat_add.comp
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp Primrec.snd))).to_comp
    exact Partrec.bind hopt (hevalC.comp hq (Computable.snd.comp Computable.snd))
  obtain ⟨c, hc⟩ := exists_ecomplexity_universal_le_of_partrec hdPlain
  refine ⟨c + 9, fun x q hle ↦ ?_⟩
  obtain ⟨p, hp, hplen⟩ := exists_length_eq_complexity' (ecomplexity_condUniversalPrefix_ne_top q x)
  set δ := q - p.length
  have hmem : x ∈ dPlain (selfDelimitingCode δ.bits ++ p) := by
    refine Part.mem_bind_iff.mpr ⟨(δ.bits, p), ?_, ?_⟩
    · exact Part.mem_coe.mpr (decodeSelfDelimiting?_selfDelimitingCode_append δ.bits p)
    · have hq_eq : p.length + δ.bits.foldr Nat.bit 0 = q := by
        rw [foldr_bit_bits]; omega
      rw [hq_eq]
      exact (hC q p x).mp hp
  have hcx : universal.complexity x ≤ (selfDelimitingCode δ.bits ++ p).length + c :=
    complexity_le_of_ecomplexity_le' (mod_cast hc _ x hmem)
  have hsd := length_selfDelimitingCode_le δ.bits
  rw [Nat.size_eq_bits_len δ] at hsd
  have hsz1 := two_mul_size_le_add_four δ.size
  have hsz2 := two_mul_size_le_add_four δ
  rw [List.length_append] at hcx
  omega

end Papers.arxiv_2605_16261
