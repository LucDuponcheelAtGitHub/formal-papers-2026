module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2609_05368.CyclicAveraging

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Explicit Kernel Algorithm (Corollary 5.8)

Computable explicit product-character enumeration, polynomial-time verification in Mathlib's
multi-stack Turing machine model (`Computability.ComputableInPolyTime`) in the explicit
$n$-vertex / cyclic-decomposition model (`Remark 5.9`), and full correctness bridge to Corollary 5.8
(`cor:kernel-algorithm`) of `arXiv:2609.05368v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05368.ExplicitCayleyInput`,
  `Papers.arxiv_2609_05368.encodeExplicitCayleyInput`,
  `Papers.arxiv_2609_05368.encodeExplicitCut`: explicit group-decomposition input and cut encodings
  with total length Θ($|\Gamma| + \mathrm{bitlen}(\mathrm{decomp}) + \mathrm{bitlen}(S)$).
- `Papers.arxiv_2609_05368.explicitMinCharIdxAlg`,
  `Papers.arxiv_2609_05368.explicitMinCharListAlg`,
  `Papers.arxiv_2609_05368.explicitKernelCutAlg`: computable product-character search and
  explicit kernel-cut output.
- `Papers.arxiv_2609_05368.computableInPolyTime_explicitMinCharIdxAlg`,
  `Papers.arxiv_2609_05368.computableInPolyTime_explicitMinCharListAlg`,
  `Papers.arxiv_2609_05368.computableInPolyTime_explicitKernelCutAlg`: deterministic
  polynomial-time guarantees (`Computability.ComputableInPolyTime`).
- `Papers.arxiv_2609_05368.explicitCayleyInputOf`,
  `Papers.arxiv_2609_05368.corollary_5_8_explicit_kernel_algorithm`: end-to-end faithfulness and
  approximation guarantees for `explicitKernelCutAlg`.
-/

public section

namespace Papers.arxiv_2609_05368

open Computability

section InputOutputEncoding

/-- Explicit cyclic-decomposition Cayley graph input `(moduli, gens)`:
`moduli = [m₀, ..., m_{k-1}]` lists the cyclic factor orders ($|\Gamma| = \prod_j m_j$) and
`gens` lists each generator $s \in S$ by its coordinate residues in $\prod_j \mathbb{Z}_{m_j}$. -/
structure ExplicitCayleyInput where
  /-- List `[m₀, ..., m_{k-1}]` of cyclic factor orders in the group decomposition. -/
  moduli : List ℕ
  /-- Symmetric generator multiset `S` encoded as a list of coordinate residue lists. -/
  gens : List (List ℕ)
  deriving DecidableEq

/-- Prefix-free encoding of a list of coordinate lists via lengths and flattened entries. -/
@[expose] def encodeFlatNatLists (xs : List (List ℕ)) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNatList encodeBinaryNatList (xs.map List.length, xs.flatten)

/-- Explicit `n`-vertex / cyclic-decomposition encoding of `(moduli, gens)`:
combines the binary encoding of `moduli`, the binary encoding of `gens`, and the unary group size
`moduli.prod` ($n = |\Gamma|$), matching Remark 5.9 (`arXiv:2609.05368v1`). -/
@[expose] def encodeExplicitCayleyInput (inp : ExplicitCayleyInput) :
    List ((Bool ⊕ (Bool ⊕ Bool)) ⊕ Unit) :=
  encodeProdList
    (encodeProdList encodeBinaryNatList encodeFlatNatLists)
    unaryUnit
    ((inp.moduli, inp.gens), inp.moduli.prod)

/-- Output encoding of a cut `K : List (List ℕ)` as a list of cyclic-coordinate vectors. -/
@[expose] def encodeExplicitCut (K : List (List ℕ)) : List (Bool ⊕ Bool) :=
  encodeFlatNatLists K

private lemma list_map_length_flatten_injective {α : Type*} {xs ys : List (List α)}
    (hlen : xs.map List.length = ys.map List.length) (hflat : xs.flatten = ys.flatten) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at hlen hflat
      obtain ⟨rfl, hflat'⟩ := List.append_inj hflat hlen.1
      rw [ih hlen.2 hflat']

theorem encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := fun p q h ↦ by
  have hL : ∀ z : α × β, (encodeProdList ea eb z).filterMap Sum.getLeft? = ea z.1 := fun z ↦ by
    simp [encodeProdList_def, Function.comp_def]
  have hR : ∀ z : α × β, (encodeProdList ea eb z).filterMap Sum.getRight? = eb z.2 := fun z ↦ by
    simp [encodeProdList_def, Function.comp_def]
  have h1 : ea p.1 = ea q.1 := by rw [← hL p, ← hL q, h]
  have h2 : eb p.2 = eb q.2 := by rw [← hR p, ← hR q, h]
  exact Prod.ext (ha h1) (hb h2)

theorem encodeFlatNatLists_injective : Function.Injective encodeFlatNatLists := fun xs ys h ↦ by
  have hp := encodeProdList_injective encodeBinaryNatList_injective encodeBinaryNatList_injective h
  exact list_map_length_flatten_injective (congrArg Prod.fst hp) (congrArg Prod.snd hp)

theorem encodeExplicitCut_injective : Function.Injective encodeExplicitCut :=
  encodeFlatNatLists_injective

theorem encodeExplicitCayleyInput_injective : Function.Injective encodeExplicitCayleyInput := by
  intro ⟨m₁, g₁⟩ ⟨m₂, g₂⟩ h
  have h1 := encodeProdList_injective
    (encodeProdList_injective encodeBinaryNatList_injective encodeFlatNatLists_injective)
    (fun a b hab ↦ by
      have hlen := congrArg List.length hab
      simpa [length_unaryUnit] using hlen) h
  have h2 := congrArg (fun z ↦ z.1) h1
  simp only at h2
  cases h2
  rfl

theorem length_encodeExplicitCayleyInput (inp : ExplicitCayleyInput) :
    (encodeExplicitCayleyInput inp).length =
      (encodeBinaryNatList inp.moduli).length +
        (encodeFlatNatLists inp.gens).length + inp.moduli.prod := by
  rcases inp with ⟨m, g⟩
  simp [encodeExplicitCayleyInput, length_unaryUnit, add_assoc]

end InputOutputEncoding

section ComputableAlgorithm

/-- Quotient sequence used in iterative mixed-radix decoding. -/
@[expose] def divQuotSeq (moduli : List ℕ) (idx : ℕ) : ℕ → ℕ
  | 0 => idx
  | j + 1 => divQuotSeq moduli idx j / moduli.getD j 0

/-- Flat offset of generator `r` in `gens.flatten`. -/
@[expose] def genOffset (gens : List (List ℕ)) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (gens.map List.length).getD i 0

/-- Computable number of generators `x ∈ gens` on which character `idx` is nontrivial (`≠ 1`). -/
@[expose] def prodCharMoveCountList (moduli : List ℕ) (gens : List (List ℕ)) (idx : ℕ) : ℕ :=
  let N := moduli.prod
  let aL := mixedRadixDecode moduli idx
  ((List.range gens.length).filter fun r ↦
    !(prodCharEqOneBool N moduli aL (gens.getD r []))).length

/-- Computable nontrivial character index `idx* ∈ [1, N)` minimizing `prodCharMoveCountList`. -/
@[expose] def explicitMinCharIdxAlg (inp : ExplicitCayleyInput) : ℕ :=
  argminRange (prodCharMoveCountList inp.moduli inp.gens) 1 (inp.moduli.prod - 1)

/-- Computable minimizing nontrivial frequency list `aL*` for `inp`. -/
@[expose] def explicitMinCharListAlg (inp : ExplicitCayleyInput) : List ℕ :=
  mixedRadixDecode inp.moduli (explicitMinCharIdxAlg inp)

/-- Computable explicit kernel cut output `K = {xL ∈ Γ | χ*(xL) = 1}` for `inp`. -/
@[expose] def explicitKernelCutAlg (inp : ExplicitCayleyInput) : List (List ℕ) :=
  let moduli := inp.moduli
  let N := moduli.prod
  let aL := explicitMinCharListAlg inp
  (List.range N).flatMap fun xIdx ↦
    let xL := mixedRadixDecode moduli xIdx
    if prodCharEqOneBool N moduli aL xL then [xL] else []

end ComputableAlgorithm

section AlgorithmHelpers

private lemma divQuotSeq_le (moduli : List ℕ) (idx j : ℕ) :
    divQuotSeq moduli idx j ≤ idx := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (Nat.div_le_self _ _).trans ih

private lemma divQuotSeq_succ_shift (m : ℕ) (ms : List ℕ) (idx j : ℕ) :
    divQuotSeq (m :: ms) idx (j + 1) = divQuotSeq ms (idx / m) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [divQuotSeq, ih]; rfl

private lemma mixedRadixDecode_eq_range_map (moduli : List ℕ) (idx : ℕ) :
    mixedRadixDecode moduli idx =
      (List.range moduli.length).map (fun j ↦ divQuotSeq moduli idx j % moduli.getD j 0) := by
  induction moduli generalizing idx with
  | nil => simp [mixedRadixDecode_nil]
  | cons m ms ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [mixedRadixDecode_cons, Function.comp_def, List.getD_cons_zero,
      List.getD_cons_succ, List.cons.injEq]
    refine ⟨rfl, ?_⟩
    rw [ih (idx / m)]
    refine List.map_congr_left fun j _ ↦ ?_
    rw [divQuotSeq_succ_shift]

private lemma filter_range_lt_length {n m : ℕ} (hmn : m ≤ n) :
    ((List.range n).filter (fun k ↦ decide (k < m))).length = m := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have hfl : (List.range n).filter (fun k ↦ decide (k < n + 1)) =
          (List.range n).filter (fun k ↦ decide (k < n)) :=
        List.filter_congr fun k hk ↦ by
          have hk' := List.mem_range.mp hk
          simp [hk', Nat.lt_succ_of_lt hk']
      have hlast : ([n].filter (fun k ↦ decide (k < n + 1))).length = 1 := by simp
      rw [hfl, ih le_rfl, hlast]
    · have hlast : ([n].filter (fun k ↦ decide (k < m))).length = 0 := by
        simp [show ¬(n < m) by omega]
      rw [hlast, add_zero, ih (Nat.lt_succ_iff.mp hlt)]

private lemma length_getD_le_flatten (gens : List (List ℕ)) (r : ℕ) :
    (gens.map List.length).getD r 0 ≤ gens.flatten.length := by
  induction gens generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | zero => simp
    | succ r' =>
      simp only [List.map_cons, List.getD_cons_succ, List.flatten_cons, List.length_append]
      exact (ih r').trans (Nat.le_add_left _ _)

private lemma genOffset_le_flatten (gens : List (List ℕ)) (r : ℕ) :
    genOffset gens r ≤ gens.flatten.length := by
  induction gens generalizing r with
  | nil => simp [genOffset]
  | cons x xs ih =>
    cases r with
    | zero => simp [genOffset]
    | succ r' =>
      simp only [genOffset, Finset.sum_range_succ', List.map_cons, List.getD_cons_zero,
        List.getD_cons_succ, List.flatten_cons, List.length_append]
      have hsub : (∑ i ∈ Finset.range r', (xs.map List.length).getD i 0) ≤ xs.flatten.length :=
        ih r'
      omega

private lemma getD_eq_range_map_flatten (gens : List (List ℕ)) (r : ℕ) :
    gens.getD r [] =
      (List.range ((gens.map List.length).getD r 0)).map
        (fun j ↦ gens.flatten.getD (genOffset gens r + j) 0) := by
  induction gens generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero, List.map_cons, genOffset, Finset.range_zero,
        Finset.sum_empty, zero_add, List.flatten_cons]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.getD_some]
    | succ r' =>
      simp only [List.getD_cons_succ, List.map_cons, genOffset, Finset.sum_range_succ',
        List.getD_cons_zero, List.flatten_cons]
      rw [ih r']
      refine List.map_congr_left fun j _ ↦ ?_
      have hidx : x.length ≤
          x.length + (∑ i ∈ Finset.range r', (xs.map List.length).getD i 0) + j := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega)]
      congr 2; simp only [genOffset]; omega

private lemma flatten_flatMap_ite_singleton {α β : Type*} (l : List α) (p : α → Bool)
    (g : α → List β) :
    (l.flatMap fun x ↦ if p x then [g x] else []).flatten =
      l.flatMap fun x ↦ if p x then g x else [] := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hpx : p x <;> simp [hpx, ih]

private lemma filter_range_length_eq_countP {α : Type*} (l : List α) (d : α) (p : α → Bool) :
    ((List.range l.length).filter fun r ↦ p (l.getD r d)).length = l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.countP_cons]
    have hflt : ((List.range xs.length).map Nat.succ).filter (fun r ↦ p ((x :: xs).getD r d)) =
        ((List.range xs.length).filter fun r ↦ p (xs.getD r d)).map Nat.succ := by
      rw [List.filter_map]
      rfl
    cases hpx : p x
    · simp only [List.getD_cons_zero, hpx, Bool.false_eq_true, ↓reduceIte, hflt, List.length_map,
        add_zero, ih]
    · simp only [List.getD_cons_zero, hpx, ↓reduceIte, List.length_cons, hflt, List.length_map, ih]

private lemma nodup_flatMap_ite_singleton {α β : Type*} {l : List α} (hl : l.Nodup)
    (p : α → Bool) (f : α → β) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.flatMap fun a ↦ if p a then [f a] else []).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    have ih' := ih hl.2 fun u hu v hv huv ↦ hf u (List.mem_cons_of_mem _ hu)
      v (List.mem_cons_of_mem _ hv) huv
    split_ifs
    · rw [List.singleton_append, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih'⟩
      simp only [List.mem_flatMap] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      split_ifs at hfb
      · simp only [List.mem_singleton] at hfb
        exact hl.1 ((hf a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hfb) ▸ hb)
      · simp at hfb
    · simpa using ih'

private lemma foldl_argmin_le (f : ℕ → ℕ) (start l : ℕ) :
    (List.range l).foldl (fun best i ↦
      let cand := start + i
      if f cand < f best then cand else best) start ≤ start + l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only at ih ⊢
    split_ifs <;> omega

end AlgorithmHelpers

section PolyTimeProofs

section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pull_poly {α₁ α₂ β αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ} {eb : β → List βΓ}
    {f₁ : α₁ → β} {f₂ : α₂ → β} (phi : α₂ → α₁)
    (hf : ComputableInPolyTime ea₁ eb f₁)
    (hea : ∀ x, ea₂ x = ea₁ (phi x)) (hf_eq : ∀ x, f₂ x = f₁ (phi x)) :
    ComputableInPolyTime ea₂ eb f₂ := by
  obtain ⟨M⟩ := computableInPolyTime_iff.mp hf
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
       time := M.time
       outputsFun := fun x ↦ by rw [hea x, hf_eq x]; exact M.outputsFun (phi x) }⟩

private lemma push_poly {α β₁ β₂ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f₁ : α → β₁} {f₂ : α → β₂}
    (hf : ComputableInPolyTime ea eb₁ f₁) (heb : ∀ x, eb₂ (f₂ x) = eb₁ (f₁ x)) :
    ComputableInPolyTime ea eb₂ f₂ := by
  obtain ⟨M⟩ := computableInPolyTime_iff.mp hf
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
       time := M.time
       outputsFun := fun x ↦ by rw [heb x]; exact M.outputsFun x }⟩

private lemma paddU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psubU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmulB {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_nat_binary

private lemma pdivB {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_nat_binary

private lemma pmodB {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_nat_binary

private lemma pltB {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_nat_binary

private lemma peqB {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_nat_binary

private lemma unary_of_le_poly [Finite αΓ] {f B : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hB : ComputableInPolyTime ea unaryUnit B) (hle : ∀ x, f x ≤ B x) :
    ComputableInPolyTime ea unaryUnit f := by
  have hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ decide (q.2 < f q.1)) :=
    pltB (psnd.comp computableInPolyTime_unary_to_binary) (pfst.comp hf)
  exact (hB.count_lt hP).of_eq fun x ↦ filter_range_lt_length (hle x)

end Comb

private lemma computableInPolyTime_divQuotSeq :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit)
      encodeBinaryNat
      (fun q : (List ℕ × ℕ) × ℕ ↦ divQuotSeq q.1.1 q.1.2 q.2) := by
  let ea : (List ℕ × ℕ) × ℕ → List ((Bool ⊕ Bool) ⊕ Unit) :=
    encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit
  let eaStep := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let initDQ : (List ℕ × ℕ) × ℕ → List Bool := fun q ↦ encodeBinaryNat q.1.2
  let stepDQ : (((List ℕ × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun s ↦
    encodeBinaryNat (ofBinaryBits s.2 / s.1.1.1.1.getD s.1.2 0)
  have hiter_eq : ∀ q i, iterUnary stepDQ initDQ q i =
      encodeBinaryNat (divQuotSeq q.1.1 q.1.2 i) := by
    intro q i
    induction i with
    | zero => rw [iterUnary_zero]; rfl
    | succ i ih =>
      simp only [iterUnary_succ, stepDQ, ih, ofBinaryBits_encodeBinaryNat, divQuotSeq]
  have hbound : ComputableInPolyTime ea unaryUnit (fun q : (List ℕ × ℕ) × ℕ ↦ q.2) := psnd
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) initDQ :=
    (pfst.comp psnd).comp computableInPolyTime_encodeBinaryNat_raw
  have hstep : ComputableInPolyTime eaStep (id : List Bool → List Bool) stepDQ := by
    have hq : ComputableInPolyTime eaStep encodeBinaryNat
        (fun s : (((List ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ ofBinaryBits s.2) :=
      (psnd : ComputableInPolyTime eaStep (id : List Bool → List Bool) Prod.snd).comp
        computableInPolyTime_ofBinaryBits
    have hqMod : ComputableInPolyTime eaStep encodeBinaryNatList
        (fun s : (((List ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ s.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp pfst
    have hqIdx : ComputableInPolyTime eaStep unaryUnit
        (fun s : (((List ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ s.1.2) :=
      pfst.comp psnd
    have hm : ComputableInPolyTime eaStep encodeBinaryNat
        (fun s : (((List ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ s.1.1.1.1.getD s.1.2 0) :=
      (hqMod.prodMk hqIdx).comp computableInPolyTime_getD_binNatList
    exact (pdivB hq hm).comp computableInPolyTime_encodeBinaryNat_raw
  have hrun := ComputableInPolyTime.iterate_unary hbound hinit hstep Polynomial.X fun q j _ ↦ by
    rw [hiter_eq]
    have hle1 : (encodeBinaryNat (divQuotSeq q.1.1 q.1.2 j)).length ≤
        (encodeBinaryNat q.1.2).length :=
      length_encodeBinaryNat_mono (divQuotSeq_le q.1.1 q.1.2 j)
    have hle2 : (encodeBinaryNat q.1.2).length ≤ (ea q).length := by
      simp only [ea, length_encodeProdList]; omega
    simpa [Polynomial.eval_X] using hle1.trans hle2
  exact (hrun.comp computableInPolyTime_ofBinaryBits).of_eq fun q ↦ by
    simp only [Function.comp_apply, hiter_eq, ofBinaryBits_encodeBinaryNat]

theorem computableInPolyTime_mixedRadixDecode :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) encodeBinaryNatList
      (fun p : List ℕ × ℕ ↦ mixedRadixDecode p.1 p.2) := by
  let ea := encodeProdList encodeBinaryNatList encodeBinaryNat
  let eaStep := encodeProdList ea unaryUnit
  have hlen : ComputableInPolyTime ea unaryUnit (fun p : List ℕ × ℕ ↦ p.1.length) :=
    (pfst : ComputableInPolyTime ea encodeBinaryNatList Prod.fst).comp
      computableInPolyTime_length_binNatList
  have hMod : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hModI : ComputableInPolyTime eaStep encodeBinaryNat
      (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1.getD q.2 0) :=
    (hMod.prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hcoord : ComputableInPolyTime eaStep encodeBinaryNat
      (fun q : (List ℕ × ℕ) × ℕ ↦ divQuotSeq q.1.1 q.1.2 q.2 % q.1.1.getD q.2 0) :=
    pmodB computableInPolyTime_divQuotSeq hModI
  exact (computableInPolyTime_build_binNatList hlen hcoord).of_eq fun p ↦
    (mixedRadixDecode_eq_range_map p.1 p.2).symm

private abbrev RawExplicitEnc :=
  encodeProdList (encodeProdList encodeBinaryNatList
    (encodeProdList encodeBinaryNatList encodeBinaryNatList)) unaryUnit

private def explicitPhi (inp : ExplicitCayleyInput) :
    (List ℕ × (List ℕ × List ℕ)) × ℕ :=
  ((inp.moduli, (inp.gens.map List.length, inp.gens.flatten)), inp.moduli.prod)

private lemma encodeExplicitCayleyInput_eq_raw (inp : ExplicitCayleyInput) :
    encodeExplicitCayleyInput inp = RawExplicitEnc (explicitPhi inp) := by
  simp only [encodeExplicitCayleyInput, RawExplicitEnc, explicitPhi, encodeFlatNatLists,
    encodeProdList_apply]

private lemma computableInPolyTime_explicitModuli :
    ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNatList
      (fun inp ↦ inp.moduli) :=
  pull_poly explicitPhi (pfst.comp pfst) encodeExplicitCayleyInput_eq_raw fun _ ↦ rfl

private lemma computableInPolyTime_explicitGensLens :
    ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNatList
      (fun inp ↦ inp.gens.map List.length) :=
  pull_poly explicitPhi ((pfst.comp psnd).comp pfst) encodeExplicitCayleyInput_eq_raw fun _ ↦ rfl

private lemma computableInPolyTime_explicitGensFlatten :
    ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNatList
      (fun inp ↦ inp.gens.flatten) :=
  pull_poly explicitPhi ((pfst.comp psnd).comp psnd) encodeExplicitCayleyInput_eq_raw fun _ ↦ rfl

private lemma computableInPolyTime_explicitModuliProdUnary :
    ComputableInPolyTime encodeExplicitCayleyInput unaryUnit
      (fun inp ↦ inp.moduli.prod) :=
  pull_poly explicitPhi psnd encodeExplicitCayleyInput_eq_raw fun _ ↦ rfl

private lemma computableInPolyTime_explicitModuliProdBin :
    ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNat
      (fun inp ↦ inp.moduli.prod) :=
  computableInPolyTime_explicitModuliProdUnary.comp computableInPolyTime_unary_to_binary

private lemma computableInPolyTime_explicitGetGen :
    ComputableInPolyTime (encodeProdList encodeExplicitCayleyInput unaryUnit) encodeBinaryNatList
      (fun p : ExplicitCayleyInput × ℕ ↦ p.1.gens.getD p.2 []) := by
  let ea := encodeProdList encodeExplicitCayleyInput unaryUnit
  have hflatLen : ComputableInPolyTime ea unaryUnit
      (fun p : ExplicitCayleyInput × ℕ ↦ p.1.gens.flatten.length) :=
    (pfst.comp computableInPolyTime_explicitGensFlatten).comp computableInPolyTime_length_binNatList
  have hlenB : ComputableInPolyTime ea encodeBinaryNat
      (fun p : ExplicitCayleyInput × ℕ ↦ (p.1.gens.map List.length).getD p.2 0) :=
    ((pfst.comp computableInPolyTime_explicitGensLens).prodMk psnd).comp
      computableInPolyTime_getD_binNatList
  have hlenU : ComputableInPolyTime ea unaryUnit
      (fun p : ExplicitCayleyInput × ℕ ↦ (p.1.gens.map List.length).getD p.2 0) :=
    unary_of_le_poly hlenB hflatLen fun p ↦ length_getD_le_flatten p.1.gens p.2
  have hoffB : ComputableInPolyTime ea encodeBinaryNat
      (fun p : ExplicitCayleyInput × ℕ ↦ genOffset p.1.gens p.2) := by
    have hFst : ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst := pfst
    have hLens : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNatList
        (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ q.1.1.gens.map List.length) :=
      (hFst.comp (pfst : ComputableInPolyTime ea encodeExplicitCayleyInput Prod.fst)).comp
        computableInPolyTime_explicitGensLens
    have hSum : ComputableInPolyTime ea encodeBinaryNat
        (fun p : ExplicitCayleyInput × ℕ ↦
          ∑ i ∈ Finset.range p.2, (p.1.gens.map List.length).getD i 0) :=
      computableInPolyTime_sum_range_binNat (psnd : ComputableInPolyTime ea unaryUnit Prod.snd)
        ((hLens.prodMk psnd).comp computableInPolyTime_getD_binNatList)
    exact hSum.of_eq fun _ ↦ rfl
  have hoffU : ComputableInPolyTime ea unaryUnit
      (fun p : ExplicitCayleyInput × ℕ ↦ genOffset p.1.gens p.2) :=
    unary_of_le_poly hoffB hflatLen fun p ↦ genOffset_le_flatten p.1.gens p.2
  have hentry : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦
        q.1.1.gens.flatten.getD (genOffset q.1.1.gens q.1.2 + q.2) 0) :=
    (((pfst.comp pfst).comp computableInPolyTime_explicitGensFlatten).prodMk
      (paddU (pfst.comp hoffU) psnd)).comp computableInPolyTime_getD_binNatList
  exact (computableInPolyTime_build_binNatList hlenU hentry).of_eq fun p ↦
    (getD_eq_range_map_flatten p.1.gens p.2).symm

theorem computableInPolyTime_prodCharDot :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat)
        (encodeProdList encodeBinaryNatList encodeBinaryNatList))
      encodeBinaryNat
      (fun q : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
        prodCharDot q.1.2 q.1.1 q.2.1 q.2.2) := by
  let ea := encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat)
    (encodeProdList encodeBinaryNatList encodeBinaryNatList)
  let eaStep := encodeProdList ea unaryUnit
  have hMod : ComputableInPolyTime ea encodeBinaryNatList
      (fun q : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ q.1.1) := pfst.comp pfst
  have hbound : ComputableInPolyTime ea unaryUnit
      (fun q : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ q.1.1.length) :=
    hMod.comp computableInPolyTime_length_binNatList
  have hAL : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun p : ((List ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ p.1.2.1) :=
    pfst.comp (psnd.comp pfst)
  have hXL : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun p : ((List ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ p.1.2.2) :=
    pfst.comp (psnd.comp psnd)
  have hN : ComputableInPolyTime eaStep encodeBinaryNat
      (fun p : ((List ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ p.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hM : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun p : ((List ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ p.1.1.1) :=
    pfst.comp hMod
  have hterm : ComputableInPolyTime eaStep encodeBinaryNat
      (fun p : ((List ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦
        p.1.2.1.getD p.2 0 * p.1.2.2.getD p.2 0 * (p.1.1.2 / p.1.1.1.getD p.2 0)) :=
    pmulB
      (pmulB ((hAL.prodMk psnd).comp computableInPolyTime_getD_binNatList)
        ((hXL.prodMk psnd).comp computableInPolyTime_getD_binNatList))
      (pdivB hN ((hM.prodMk psnd).comp computableInPolyTime_getD_binNatList))
  exact (computableInPolyTime_sum_range_binNat hbound hterm).of_eq fun _ ↦ rfl

theorem computableInPolyTime_prodCharEqOneBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat)
        (encodeProdList encodeBinaryNatList encodeBinaryNatList))
      encodeBool
      (fun q : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
        prodCharEqOneBool q.1.2 q.1.1 q.2.1 q.2.2) := by
  let ea := encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat)
    (encodeProdList encodeBinaryNatList encodeBinaryNatList)
  have hN : ComputableInPolyTime ea encodeBinaryNat
      (fun q : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ q.1.2) := pfst.comp psnd
  exact (peqB (pmodB computableInPolyTime_prodCharDot hN) (pconst 0)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_prodCharMoveCountList :
    ComputableInPolyTime (encodeProdList encodeExplicitCayleyInput encodeBinaryNat)
      encodeBinaryNat
      (fun p : ExplicitCayleyInput × ℕ ↦
        prodCharMoveCountList p.1.moduli p.1.gens p.2) := by
  let ea := encodeProdList encodeExplicitCayleyInput encodeBinaryNat
  let eaStep := encodeProdList ea unaryUnit
  have hbound : ComputableInPolyTime ea unaryUnit
      (fun p : ExplicitCayleyInput × ℕ ↦ p.1.gens.length) := by
    have h := ((pfst : ComputableInPolyTime ea encodeExplicitCayleyInput Prod.fst).comp
      computableInPolyTime_explicitGensLens).comp computableInPolyTime_length_binNatList
    exact h.of_eq fun p ↦ List.length_map List.length
  have hInp : ComputableInPolyTime eaStep encodeExplicitCayleyInput
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ q.1.1) :=
    (pfst : ComputableInPolyTime eaStep ea Prod.fst).comp
      (pfst : ComputableInPolyTime ea encodeExplicitCayleyInput Prod.fst)
  have hMod : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ q.1.1.moduli) :=
    hInp.comp computableInPolyTime_explicitModuli
  have hN : ComputableInPolyTime eaStep encodeBinaryNat
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ q.1.1.moduli.prod) :=
    hInp.comp computableInPolyTime_explicitModuliProdBin
  have hIdx : ComputableInPolyTime eaStep encodeBinaryNat
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have haL : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ mixedRadixDecode q.1.1.moduli q.1.2) :=
    (hMod.prodMk hIdx).comp computableInPolyTime_mixedRadixDecode
  have hxL : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦ q.1.1.gens.getD q.2 []) :=
    (hInp.prodMk psnd).comp computableInPolyTime_explicitGetGen
  have hEq : ComputableInPolyTime eaStep encodeBool
      (fun q : (ExplicitCayleyInput × ℕ) × ℕ ↦
        prodCharEqOneBool q.1.1.moduli.prod q.1.1.moduli
          (mixedRadixDecode q.1.1.moduli q.1.2) (q.1.1.gens.getD q.2 [])) :=
    ((hMod.prodMk hN).prodMk (haL.prodMk hxL)).comp computableInPolyTime_prodCharEqOneBool
  exact (hbound.count_lt hEq.not).comp computableInPolyTime_unary_to_binary

theorem computableInPolyTime_explicitMinCharIdxAlg :
    ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNat explicitMinCharIdxAlg := by
  let stepMin : (ExplicitCayleyInput × ℕ) × List Bool → List Bool := fun q ↦
    let best := ofBinaryBits q.2
    let cand := 1 + q.1.2
    if prodCharMoveCountList q.1.1.moduli q.1.1.gens cand <
        prodCharMoveCountList q.1.1.moduli q.1.1.gens best then
      encodeBinaryNat cand
    else normalizeBinaryBits q.2
  let initMin : ExplicitCayleyInput → List Bool := fun _ ↦ encodeBinaryNat 1
  let ag := fun (inp : ExplicitCayleyInput) (l : ℕ) ↦
    (List.range l).foldl (fun best i ↦
      let cand := 1 + i
      if prodCharMoveCountList inp.moduli inp.gens cand <
          prodCharMoveCountList inp.moduli inp.gens best then cand else best) 1
  have hiter_eq : ∀ inp l, iterUnary stepMin initMin inp l = encodeBinaryNat (ag inp l) := by
    intro inp l
    induction l with
    | zero => rw [iterUnary_zero]; rfl
    | succ l ih =>
      rw [iterUnary_succ]
      simp only [stepMin, ih, ofBinaryBits_encodeBinaryNat, ag, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      split_ifs
      · rfl
      · exact (normalizeBinaryBits_eq_encodeBinaryNat (encodeBinaryNat (ag inp l))).trans
          (by rw [ofBinaryBits_encodeBinaryNat])
  have hag_le : ∀ inp l, ag inp l ≤ 1 + l := fun inp l ↦
    foldl_argmin_le (prodCharMoveCountList inp.moduli inp.gens) 1 l
  have hbound : ComputableInPolyTime encodeExplicitCayleyInput unaryUnit
      (fun inp ↦ inp.moduli.prod - 1) :=
    psubU computableInPolyTime_explicitModuliProdUnary (pconst 1)
  have hinit : ComputableInPolyTime encodeExplicitCayleyInput (id : List Bool → List Bool)
      initMin :=
    pconst (encodeBinaryNat 1)
  let eaStep := encodeProdList (encodeProdList encodeExplicitCayleyInput unaryUnit)
    (id : List Bool → List Bool)
  have hstep : ComputableInPolyTime eaStep (id : List Bool → List Bool) stepMin := by
    have hbest : ComputableInPolyTime eaStep encodeBinaryNat
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦ ofBinaryBits q.2) :=
      (psnd : ComputableInPolyTime eaStep (id : List Bool → List Bool) Prod.snd).comp
        computableInPolyTime_ofBinaryBits
    have hi : ComputableInPolyTime eaStep unaryUnit
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦ q.1.2) :=
      pfst.comp psnd
    have hcandU : ComputableInPolyTime eaStep unaryUnit
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦ 1 + q.1.2) :=
      paddU (pconst 1) hi
    have hcand : ComputableInPolyTime eaStep encodeBinaryNat
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦ 1 + q.1.2) :=
      hcandU.comp computableInPolyTime_unary_to_binary
    have hInp : ComputableInPolyTime eaStep encodeExplicitCayleyInput
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦ q.1.1) :=
      pfst.comp pfst
    have hcBest : ComputableInPolyTime eaStep encodeBinaryNat
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦
          prodCharMoveCountList q.1.1.moduli q.1.1.gens (ofBinaryBits q.2)) :=
      (hInp.prodMk hbest).comp computableInPolyTime_prodCharMoveCountList
    have hcCand : ComputableInPolyTime eaStep encodeBinaryNat
        (fun q : (ExplicitCayleyInput × ℕ) × List Bool ↦
          prodCharMoveCountList q.1.1.moduli q.1.1.gens (1 + q.1.2)) :=
      (hInp.prodMk hcand).comp computableInPolyTime_prodCharMoveCountList
    have hite := (pltB hcCand hcBest).ite
      (hcand.comp computableInPolyTime_encodeBinaryNat_raw)
      ((psnd : ComputableInPolyTime eaStep (id : List Bool → List Bool) Prod.snd).comp
        computableInPolyTime_normalizeBinaryBits)
    exact hite.of_eq fun q ↦ by
      simp only [Function.comp_apply, stepMin]
      by_cases h : prodCharMoveCountList q.1.1.moduli q.1.1.gens (1 + q.1.2) <
          prodCharMoveCountList q.1.1.moduli q.1.1.gens (ofBinaryBits q.2) <;>
        simp [h]
  have hlen_nat : ∀ m : ℕ, (encodeBinaryNat m).length ≤ m + 1 := fun m ↦ by
    refine (length_encodeBinaryNat_le m).trans (Nat.succ_le_succ ?_)
    rcases m with _ | m
    · simp
    · exact (Nat.log_lt_self 2 (by omega)).le
  have hrun := ComputableInPolyTime.iterate_unary hbound hinit hstep
      (Polynomial.X + Polynomial.C 2) fun inp j hj ↦ by
    rw [hiter_eq]
    have hle1 : (encodeBinaryNat (ag inp j)).length ≤ ag inp j + 1 := hlen_nat (ag inp j)
    have hle2 : ag inp j ≤ inp.moduli.prod + 1 := by
      have := hag_le inp j; omega
    have hle3 : inp.moduli.prod ≤ (encodeExplicitCayleyInput inp).length := by
      rw [length_encodeExplicitCayleyInput]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  exact (hrun.comp computableInPolyTime_ofBinaryBits).of_eq fun inp ↦ by
    simp only [Function.comp_apply, hiter_eq, ofBinaryBits_encodeBinaryNat]; rfl

theorem computableInPolyTime_explicitMinCharListAlg :
    ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNatList explicitMinCharListAlg :=
  (computableInPolyTime_explicitModuli.prodMk computableInPolyTime_explicitMinCharIdxAlg).comp
    computableInPolyTime_mixedRadixDecode

theorem computableInPolyTime_explicitKernelCutAlg :
    ComputableInPolyTime encodeExplicitCayleyInput encodeExplicitCut explicitKernelCutAlg := by
  let eaStep := encodeProdList encodeExplicitCayleyInput unaryUnit
  have hMod : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : ExplicitCayleyInput × ℕ ↦ q.1.moduli) :=
    pfst.comp computableInPolyTime_explicitModuli
  have hN : ComputableInPolyTime eaStep encodeBinaryNat
      (fun q : ExplicitCayleyInput × ℕ ↦ q.1.moduli.prod) :=
    pfst.comp computableInPolyTime_explicitModuliProdBin
  have hxIdx : ComputableInPolyTime eaStep encodeBinaryNat
      (fun q : ExplicitCayleyInput × ℕ ↦ q.2) :=
    psnd.comp computableInPolyTime_unary_to_binary
  have hxL : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : ExplicitCayleyInput × ℕ ↦ mixedRadixDecode q.1.moduli q.2) :=
    (hMod.prodMk hxIdx).comp computableInPolyTime_mixedRadixDecode
  have hkeep : ComputableInPolyTime eaStep encodeBool
      (fun q : ExplicitCayleyInput × ℕ ↦
        prodCharEqOneBool q.1.moduli.prod q.1.moduli (explicitMinCharListAlg q.1)
          (mixedRadixDecode q.1.moduli q.2)) :=
    ((hMod.prodMk hN).prodMk
      ((pfst.comp computableInPolyTime_explicitMinCharListAlg).prodMk hxL)).comp
        computableInPolyTime_prodCharEqOneBool
  have hmodLen : ComputableInPolyTime eaStep encodeBinaryNatList
      (fun q : ExplicitCayleyInput × ℕ ↦ [q.1.moduli.length]) :=
    (hMod.comp computableInPolyTime_length_binNatList).comp
      computableInPolyTime_unary_to_binary |>.comp computableInPolyTime_singleton_binNatList
  have hmapLen : ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNatList
      (fun inp ↦ (explicitKernelCutAlg inp).map List.length) := by
    have h1 := computableInPolyTime_build_flatMap_binNatList
      computableInPolyTime_explicitModuliProdUnary (hkeep.ite hmodLen (pconst []))
    refine h1.of_eq fun inp ↦ ?_
    simp only [explicitKernelCutAlg, List.map_flatMap]
    refine List.flatMap_congr fun xIdx _ ↦ ?_
    split_ifs <;> simp
  have hflat : ComputableInPolyTime encodeExplicitCayleyInput encodeBinaryNatList
      (fun inp ↦ (explicitKernelCutAlg inp).flatten) := by
    have h2 := computableInPolyTime_build_flatMap_binNatList
      computableInPolyTime_explicitModuliProdUnary (hkeep.ite hxL (pconst []))
    refine h2.of_eq fun inp ↦ ?_
    simp only [explicitKernelCutAlg, flatten_flatMap_ite_singleton]
  exact push_poly (hmapLen.prodMk hflat) fun _ ↦ rfl

end PolyTimeProofs

section CorrectnessBridge

/-- Construct the explicit cyclic-decomposition input `ExplicitCayleyInput` from an additive
equivalence `e : Γ ≃+ ∀ j : Fin k, ZMod (n j)` and a generator list `S_list : List Γ`. -/
def explicitCayleyInputOf {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {n : Fin k → ℕ}
    (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ) : ExplicitCayleyInput where
  moduli := List.ofFn n
  gens := S_list.map fun s ↦ tupleToNatList (e s)

/-- Definitional unfolding of `explicitCayleyInputOf`. -/
theorem explicitCayleyInputOf_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {n : Fin k → ℕ}
    (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ) :
    explicitCayleyInputOf e S_list =
      { moduli := List.ofFn n, gens := S_list.map fun s ↦ tupleToNatList (e s) } := by rfl

private lemma prodCharMoveCountList_eq_prodCharMoveCount {Γ : Type*} [AddCommGroup Γ]
    {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]
    (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ) (idx : ℕ) :
    prodCharMoveCountList (explicitCayleyInputOf e S_list).moduli
        (explicitCayleyInputOf e S_list).gens idx =
      prodCharMoveCount n ((S_list : Multiset Γ).map e)
        (natListToTuple n (mixedRadixDecode (List.ofFn n) idx)) := by
  have hpos : ∀ m ∈ List.ofFn n, 0 < m := by
    intro m hm; obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hm
    exact Nat.pos_of_ne_zero (NeZero.ne (n j))
  have ha_len : (mixedRadixDecode (List.ofFn n) idx).length = k := by simp
  have ha_lt : ∀ j : Fin k, (mixedRadixDecode (List.ofFn n) idx).getD j.1 0 < n j := by
    intro j; simpa using getD_mixedRadixDecode_lt (List.ofFn n) idx j.1 hpos (by simp)
  have ha_back : tupleToNatList (natListToTuple n (mixedRadixDecode (List.ofFn n) idx)) =
      mixedRadixDecode (List.ofFn n) idx :=
    tupleToNatList_natListToTuple (n := n) _ ha_len ha_lt
  rw [prodCharMoveCountList, prodCharMoveCount_def, explicitCayleyInputOf, ha_back]
  simp only [Multiset.map_coe, Multiset.coe_countP]
  rw [filter_range_length_eq_countP (S_list.map fun s ↦ tupleToNatList (e s)) []
      (fun x ↦ !(prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
        (mixedRadixDecode (List.ofFn n) idx) x)),
    List.countP_map, List.countP_map]
  refine List.countP_congr fun s _ ↦ ?_
  simp

/-- `explicitMinCharListAlg` matches `tupleToNatList` of `explicitMinTuple`. -/
theorem explicitMinCharListAlg_eq_tupleToNatList {Γ : Type*} [AddCommGroup Γ]
    {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]
    (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ) :
    explicitMinCharListAlg (explicitCayleyInputOf e S_list) =
      tupleToNatList (explicitMinTuple n ((S_list : Multiset Γ).map e)) := by
  have hfun : prodCharMoveCountList (explicitCayleyInputOf e S_list).moduli
      (explicitCayleyInputOf e S_list).gens =
      fun i ↦ prodCharMoveCount n ((S_list : Multiset Γ).map e)
        (natListToTuple n (mixedRadixDecode (List.ofFn n) i)) :=
    funext (prodCharMoveCountList_eq_prodCharMoveCount e S_list)
  have hidx : explicitMinCharIdxAlg (explicitCayleyInputOf e S_list) =
      argminRange (fun i ↦ prodCharMoveCount n ((S_list : Multiset Γ).map e)
        (natListToTuple n (mixedRadixDecode (List.ofFn n) i))) 1 ((List.ofFn n).prod - 1) := by
    rw [explicitMinCharIdxAlg, hfun]; rfl
  have hpos : ∀ m ∈ List.ofFn n, 0 < m := by
    intro m hm; obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hm
    exact Nat.pos_of_ne_zero (NeZero.ne (n j))
  rw [explicitMinCharListAlg, hidx, explicitMinTuple_def]
  symm
  refine tupleToNatList_natListToTuple (n := n) _ (by simp) fun j ↦ ?_
  simpa using getD_mixedRadixDecode_lt (List.ofFn n) _ j.1 hpos (by simp)

/-- Every element in `explicitKernelCutAlg` lies in the explicit kernel cut `explicitKernelCut`,
with exact membership equivalence and no duplicates. -/
theorem mem_explicitKernelCutAlg_iff {Γ : Type*} [AddCommGroup Γ]
    {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]
    (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ)
    (hS : IsValidCayleyMultiset (S_list : Multiset Γ)) (x : Γ) :
    tupleToNatList (e x) ∈ explicitKernelCutAlg (explicitCayleyInputOf e S_list) ↔
      x ∈ explicitKernelCut e (S_list : Multiset Γ) hS := by
  have hpos : ∀ m ∈ List.ofFn n, 0 < m := by
    intro m hm; obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hm
    exact Nat.pos_of_ne_zero (NeZero.ne (n j))
  set inp := explicitCayleyInputOf e S_list
  have hmod : inp.moduli = List.ofFn n := rfl
  have haL : explicitMinCharListAlg inp =
      tupleToNatList (explicitMinTuple n ((S_list : Multiset Γ).map e)) :=
    explicitMinCharListAlg_eq_tupleToNatList e S_list
  have hx_len : (tupleToNatList (e x)).length = (List.ofFn n).length := by
    simp [length_tupleToNatList]
  have hx_lt : ∀ j < (List.ofFn n).length,
      (tupleToNatList (e x)).getD j 0 < (List.ofFn n).getD j 0 := by
    intro j hj
    have hjk : j < k := by simpa using hj
    rw [getD_tupleToNatList _ j hjk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjk, ↓reduceDIte, Option.getD_some]
    exact ZMod.val_lt _
  have heqv : prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
      (explicitMinCharListAlg inp) (tupleToNatList (e x)) = true ↔
      x ∈ explicitKernelCut e (S_list : Multiset Γ) hS := by
    rw [haL, mem_explicitKernelCut_iff, explicitMinChar_def,
      decompAddChar_apply, prodAddChar_eq_one_iff_prodCharEqOneBool]
  rw [← heqv]
  simp only [explicitKernelCutAlg, hmod, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨xIdx, _, hxmem⟩
    split_ifs at hxmem with hok
    · simp only [List.mem_singleton] at hxmem
      rwa [hxmem]
    · simp at hxmem
  · intro hok
    refine ⟨mixedRadixEncode (List.ofFn n) (tupleToNatList (e x)),
      mixedRadixEncode_lt_prod (List.ofFn n) (tupleToNatList (e x)) hpos hx_len hx_lt, ?_⟩
    rw [mixedRadixDecode_mixedRadixEncode (List.ofFn n) (tupleToNatList (e x)) hx_len hx_lt]
    simp [hok]

/-- `explicitKernelCutAlg` outputs a duplicate-free list of length ≤ `|Γ|`. -/
theorem nodup_explicitKernelCutAlg {Γ : Type*} [AddCommGroup Γ]
    {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]
    (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ) :
    (explicitKernelCutAlg (explicitCayleyInputOf e S_list)).Nodup := by
  have hpos : ∀ m ∈ List.ofFn n, 0 < m := by
    intro m hm; obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hm
    exact Nat.pos_of_ne_zero (NeZero.ne (n j))
  rw [explicitKernelCutAlg]
  have hmod : (explicitCayleyInputOf e S_list).moduli = List.ofFn n := rfl
  rw [hmod]
  refine nodup_flatMap_ite_singleton List.nodup_range _ (mixedRadixDecode (List.ofFn n))
    fun a ha b hb hab ↦ ?_
  have h1 := congrArg (mixedRadixEncode (List.ofFn n)) hab
  rwa [mixedRadixEncode_mixedRadixDecode _ _ hpos (List.mem_range.mp ha),
    mixedRadixEncode_mixedRadixDecode _ _ hpos (List.mem_range.mp hb)] at h1

/-- **Corollary 5.8 (`cor:kernel-algorithm`, `arXiv:2609.05368v1`)**:
In the explicit $n$-vertex / cyclic-decomposition model (`encodeExplicitCayleyInput`),
`explicitKernelCutAlg` is deterministically computable in polynomial time (`ComputableInPolyTime`)
and for any explicit decomposition `e : Γ ≃+ ∀ j : Fin k, ZMod (n j)` and symmetric generator list
`S_list`, its output `K = {x | tupleToNatList (e x) ∈ explicitKernelCutAlg inp}` is a duplicate-free
enumeration of `explicitKernelCut e S hS` satisfying:
1. `IsNontrivialCut K`;
2. `ψ_G(K) ≤ (q* / (q* - 1)) * ρ(S) * GL(G)` (`q* = charImageCard (explicitMinChar e S hS)`);
3. `ψ_G(K) ≤ 2 * ρ(S) * ψ(G)`. -/
theorem corollary_5_8_explicit_kernel_algorithm.{u} :
    ComputableInPolyTime encodeExplicitCayleyInput encodeExplicitCut explicitKernelCutAlg ∧
      ∀ {Γ : Type u} [AddCommGroup Γ] [Fintype Γ] {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]
        (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S_list : List Γ)
        (hS : IsValidCayleyMultiset (S_list : Multiset Γ)),
        let inp := explicitCayleyInputOf e S_list
        let K : Set Γ := {x : Γ | tupleToNatList (e x) ∈ explicitKernelCutAlg inp}
        K = explicitKernelCut e (S_list : Multiset Γ) hS ∧
          (explicitKernelCutAlg inp).Nodup ∧
          IsNontrivialCut K ∧
          hS.cayley.cutSparsity K ≤
            ((charImageCard (explicitMinChar e (S_list : Multiset Γ) hS) : ℝ) /
              ((charImageCard (explicitMinChar e (S_list : Multiset Γ) hS) : ℝ) - 1)) *
              maxAvgCycleDist (S_list : Multiset Γ) * hS.cayley.glSDP ∧
          hS.cayley.cutSparsity K ≤
            2 * maxAvgCycleDist (S_list : Multiset Γ) * hS.cayley.sparsestCut := by
  refine ⟨computableInPolyTime_explicitKernelCutAlg, ?_⟩
  intro Γ _ _ k n _ e S_list hS
  have hK : {x : Γ | tupleToNatList (e x) ∈
      explicitKernelCutAlg (explicitCayleyInputOf e S_list)} =
      explicitKernelCut e (S_list : Multiset Γ) hS := by
    ext x; exact mem_explicitKernelCutAlg_iff e S_list hS x
  refine ⟨hK, nodup_explicitKernelCutAlg e S_list, ?_, ?_, ?_⟩
  · rw [hK]; exact isNontrivialCut_explicitKernelCut e hS
  · rw [hK]; exact cutSparsity_explicitKernelCut_le_glSDP e hS
  · rw [hK]; exact cutSparsity_explicitKernelCut_le_sparsestCut e hS

example :
    ∃ (e : (Fin 2 → ZMod 2) ≃+ ∀ j : Fin 2, ZMod ((fun _ ↦ 2) j))
      (S_list : List (Fin 2 → ZMod 2))
      (hS : IsValidCayleyMultiset (S_list : Multiset (Fin 2 → ZMod 2))),
      let inp := explicitCayleyInputOf e S_list
      let K : Set (Fin 2 → ZMod 2) :=
        {x | tupleToNatList (e x) ∈ explicitKernelCutAlg inp}
      K = explicitKernelCut e (S_list : Multiset (Fin 2 → ZMod 2)) hS ∧
        (explicitKernelCutAlg inp).Nodup ∧ IsNontrivialCut K ∧
        hS.cayley.cutSparsity K ≤
          2 * maxAvgCycleDist (S_list : Multiset (Fin 2 → ZMod 2)) *
            hS.cayley.sparsestCut := by
  let S_list : List (Fin 2 → ZMod 2) := [Pi.single 0 1, Pi.single 1 1]
  have hS : IsValidCayleyMultiset (S_list : Multiset (Fin 2 → ZMod 2)) :=
    isValidCayleyMultiset_f2SqCycleMultiset
  obtain ⟨hK, hnd, hcut, _, hsp⟩ :=
    corollary_5_8_explicit_kernel_algorithm.2 (AddEquiv.refl (Fin 2 → ZMod 2)) S_list hS
  exact ⟨AddEquiv.refl (Fin 2 → ZMod 2), S_list, hS, hK, hnd, hcut, hsp⟩

end CorrectnessBridge

end Papers.arxiv_2609_05368
