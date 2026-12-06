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

public import Papers.arxiv_2605_16261.Enumeration
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Computability.Primrec.List

/-!
# Measure Density Lemma and Extension Volume Corollaries (`arXiv:2605.16261`, §4.1)

This module defines the strict, relaxed, and past extension sets `extSet`, `extSetRelax`, and
`pastExtSet` at exponential scale `2^n`, constructs the primitive recursive past-volume counter
`pastExtCount`, and proves:

* **Lemma `lemma:measure_density`, Item 1** (`exists_condUniversalProbBits_le_extSet_mul` and
  `exists_condUniversalProbBits_le_extSet_mul_of_length_lt`):
  `m(y | n) ≤ 2^c · |T_n(y)| · 2^{-2^n}`.
* **Lemma `lemma:measure_density`, Item 2** (`exists_extSetRelax_mul_le_condUniversalProbBits`):
  `|T^δ_n(y)| · 2^{-(2^n + 2δ + c)} ≤ m(y | n)`.
* **Corollary `cor:relaxed_strict`** (`exists_extSetRelax_le_two_pow_mul_extSet`):
  `|T^δ_n(y)| ≤ 2^{2δ + c} · |T_n(y)|`.
* **Corollary `cor:conditioning_shift`** (`exists_extSet_le_two_pow_mul_extSet_of_condBaseV`):
  if `C_V(y | z) ≤ δ`, then `|T_n(z)| ≤ 2^{4δ + c} · |T_n(y)|`.

## Main definitions

* `Papers.«arxiv-2605.16261».extSet`, `extSetRelax`: strict and relaxed extension sets
  `T_n(y)` and `T^δ_n(y)`.
* `Papers.«arxiv-2605.16261».pastExtSet`, `pastExtCount`: past extension set `St^T_n(y)` and its
  primitive recursive cardinality.
-/

public section

open scoped BigOperators Filter Topology

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable Filter

/-! ### Extension sets `T_n(y)`, `T^δ_n(y)`, and `St^T_n(y)` -/

/-- Standard extension set at exponential threshold `2^n`:
`T_n(y) = {s | C_V(⟨y, s⟩) ≤ 2^n}` (`arXiv:2605.16261`, §4). -/
def extSet (n : ℕ) (y : List Bool) : Set (List Bool) :=
  {s | baseV.complexity (bitPair y s) ≤ 2 ^ n}

/-- Relaxed extension set at threshold `2^n + δ`:
`T^δ_n(y) = {s | C_V(⟨y, s⟩) ≤ 2^n + δ}` (`arXiv:2605.16261`, §4.1). -/
def extSetRelax (n δ : ℕ) (y : List Bool) : Set (List Bool) :=
  {s | baseV.complexity (bitPair y s) ≤ 2 ^ n + δ}

/-- Past extension set discovered in `baseVTable` up to step `T` (inclusive):
`St^T_n(y) = {s | ∃ k ≤ 2^n, (⟨y, s⟩, k) ∈ baseVTable (T + 1)}` (`arXiv:2605.16261`, §4.5). -/
def pastExtSet (T n : ℕ) (y : List Bool) : Set (List Bool) :=
  {s | ∃ k ≤ 2 ^ n, (bitPair y s, k) ∈ baseVTable (T + 1)}

/-- Membership characterization for `extSet`. -/
theorem mem_extSet {n : ℕ} {y s : List Bool} :
    s ∈ extSet n y ↔ baseV.complexity (bitPair y s) ≤ 2 ^ n := Iff.rfl

/-- Membership characterization for `extSetRelax`. -/
theorem mem_extSetRelax {n δ : ℕ} {y s : List Bool} :
    s ∈ extSetRelax n δ y ↔ baseV.complexity (bitPair y s) ≤ 2 ^ n + δ := Iff.rfl

/-- Membership characterization for `pastExtSet`. -/
theorem mem_pastExtSet {T n : ℕ} {y s : List Bool} :
    s ∈ pastExtSet T n y ↔ ∃ k ≤ 2 ^ n, (bitPair y s, k) ∈ baseVTable (T + 1) := Iff.rfl

/-- `extSet n y = extSetRelax n 0 y`. -/
theorem extSet_eq_extSetRelax_zero (n : ℕ) (y : List Bool) :
    extSet n y = extSetRelax n 0 y := by
  ext s; simp [extSet, extSetRelax]

/-- `extSet n y ⊆ extSetRelax n δ y`. -/
theorem extSet_subset_extSetRelax (n δ : ℕ) (y : List Bool) :
    extSet n y ⊆ extSetRelax n δ y := fun _ h ↦ le_trans h (Nat.le_add_right _ _)

/-- `pastExtSet T n y ⊆ extSet n y`. -/
theorem pastExtSet_subset_extSet (T n : ℕ) (y : List Bool) :
    pastExtSet T n y ⊆ extSet n y := fun _ ⟨_, hk, hmem⟩ ↦
  (complexity_le_of_mem_baseVTable hmem).trans hk

/-- `extSetRelax n δ y` is finite (and bounded by `2 ^ (2^n + δ + 1)`). -/
theorem finite_and_ncard_extSetRelax_lt (n δ : ℕ) (y : List Bool) :
    (extSetRelax n δ y).Finite ∧ (extSetRelax n δ y).ncard < 2 ^ (2 ^ n + δ + 1) := by
  have hlt : ({s : List Bool | baseV.ecomplexity (bitPair y s) ≤ (2 ^ n + δ : ℕ)}).encard <
      (2 ^ (2 ^ n + δ + 1) : ℕ) := by
    have hinj : Function.Injective (fun s : List Bool ↦ bitPair y s) := fun s₁ s₂ h ↦
      (Prod.mk.inj (bitPair_injective h)).2
    exact baseV.encard_setOf_ecomplexity_le_lt hinj (2 ^ n + δ)
  have heq : extSetRelax n δ y =
      {s : List Bool | baseV.ecomplexity (bitPair y s) ≤ (2 ^ n + δ : ℕ)} := by
    ext s
    simp only [extSetRelax, Set.mem_ofPred_eq, ← natCast_complexity_baseV, Nat.cast_le]
  rw [heq]
  exact Set.encard_lt_coe_iff_finite_ncard_lt.mp hlt

/-- `extSet n y` is finite. -/
theorem finite_extSet (n : ℕ) (y : List Bool) : (extSet n y).Finite :=
  (finite_and_ncard_extSetRelax_lt n 0 y).1.subset (extSet_subset_extSetRelax n 0 y)

/-- `pastExtSet T n y` is finite. -/
theorem finite_pastExtSet (T n : ℕ) (y : List Bool) : (pastExtSet T n y).Finite :=
  (finite_extSet n y).subset (pastExtSet_subset_extSet T n y)

/-! ### Primitive recursive deduplication and `pastExtCount` -/

/-- Primitive recursive list deduplication preserving first occurrence order. -/
def listDedup {α : Type*} [DecidableEq α] (L : List α) : List α :=
  L.foldl (fun acc x ↦ if x ∈ acc then acc else acc ++ [x]) []

/-- `listDedup` is primitive recursive. -/
theorem primrec_listDedup {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (listDedup : List α → List α) := by
  have hmem : PrimrecPred fun arg : List α × (List α × α) ↦ arg.2.2 ∈ arg.2.1 :=
    primrecRel_list_mem.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ fun (_ : List α) (ax : List α × α) ↦
      if ax.2 ∈ ax.1 then ax.1 else ax.1 ++ [ax.2] :=
    Primrec₂.mk <| Primrec.ite hmem (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
  exact (Primrec.list_foldl Primrec.id (Primrec.const []) hstep).of_eq fun _ ↦ rfl

private theorem mem_listDedup_aux {α : Type*} [DecidableEq α] (acc L : List α) (x : α) :
    x ∈ L.foldl (fun a y ↦ if y ∈ a then a else a ++ [y]) acc ↔ x ∈ acc ∨ x ∈ L := by
  induction L generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    by_cases h : hd ∈ acc
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (ha | ht)
        · exact Or.inl ha
        · exact Or.inr (Or.inr ht)
      · rintro (ha | rfl | ht)
        · exact Or.inl ha
        · exact Or.inl h
        · exact Or.inr ht
    · simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]
      tauto

private theorem nodup_listDedup_aux {α : Type*} [DecidableEq α] (acc L : List α)
    (hacc : acc.Nodup) :
    (L.foldl (fun a y ↦ if y ∈ a then a else a ++ [y]) acc).Nodup := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rw [List.foldl_cons]
    by_cases h : hd ∈ acc
    · simp only [h, ↓reduceIte]
      exact ih acc hacc
    · simp only [h, ↓reduceIte]
      refine ih (acc ++ [hd]) ?_
      rw [List.nodup_append]
      exact ⟨hacc, List.nodup_singleton hd, fun a ha b hb heq ↦ by
        rw [List.mem_singleton.mp hb] at heq
        exact h (heq ▸ ha)⟩

/-- `x ∈ listDedup L ↔ x ∈ L`. -/
theorem mem_listDedup {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    x ∈ listDedup L ↔ x ∈ L := by
  simpa [listDedup] using mem_listDedup_aux [] L x

/-- `(listDedup L).Nodup`. -/
theorem nodup_listDedup {α : Type*} [DecidableEq α] (L : List α) : (listDedup L).Nodup :=
  nodup_listDedup_aux [] L List.nodup_nil

/-- Primitive recursive count of past extensions `|St^T_n(y)|`. -/
def pastExtCount (T n : ℕ) (y : List Bool) : ℕ :=
  (listDedup (((baseVTable (T + 1)).filter
    fun p ↦ decide (p.2 ≤ 2 ^ n ∧ bitPair y (bitSnd p.1) = p.1)).map fun p ↦ bitSnd p.1)).length

/-- `pastExtCount` is primitive recursive in `(T, n, y)`. -/
theorem primrec_pastExtCount :
    Primrec fun arg : (ℕ × ℕ) × List Bool ↦ pastExtCount arg.1.1 arg.1.2 arg.2 := by
  have hcond : PrimrecPred fun z : ((ℕ × ℕ) × List Bool) × (List Bool × ℕ) ↦
      z.2.2 ≤ 2 ^ z.1.1.2 ∧ bitPair z.1.2 (bitSnd z.2.1) = z.2.1 :=
    PrimrecPred.and
      (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
        (primrec_two_pow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.eq.comp
        (primrec₂_bitPair.comp (Primrec.snd.comp Primrec.fst)
          (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd))
  have hflat : Primrec fun arg : (ℕ × ℕ) × List Bool ↦
      (baseVTable (arg.1.1 + 1)).flatMap fun p ↦
        if p.2 ≤ 2 ^ arg.1.2 ∧ bitPair arg.2 (bitSnd p.1) = p.1 then [bitSnd p.1] else [] :=
    Primrec.list_flatMap
      (primrec_baseVTable.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  exact (Primrec.list_length.comp (primrec_listDedup.comp hflat)).of_eq fun arg ↦ by
    dsimp only [pastExtCount]
    congr 2
    induction baseVTable (arg.1.1 + 1) with
    | nil => simp
    | cons hd tl ih =>
      by_cases h : hd.2 ≤ 2 ^ arg.1.2 ∧ bitPair arg.2 (bitSnd hd.1) = hd.1 <;> simp [h, ih]

/-- `pastExtCount T n y = (pastExtSet T n y).ncard`. -/
theorem pastExtCount_eq_ncard (T n : ℕ) (y : List Bool) :
    pastExtCount T n y = (pastExtSet T n y).ncard := by
  let L := listDedup (((baseVTable (T + 1)).filter
    fun p ↦ decide (p.2 ≤ 2 ^ n ∧ bitPair y (bitSnd p.1) = p.1)).map fun p ↦ bitSnd p.1)
  have hset : pastExtSet T n y = ↑L.toFinset := by
    ext s
    simp only [pastExtSet, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, L, mem_listDedup,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hmem⟩
      exact ⟨(bitPair y s, k), ⟨hmem, hk, by simp⟩, by simp⟩
    · rintro ⟨⟨z, k⟩, ⟨hmem, hk, hz⟩, rfl⟩
      exact ⟨k, hk, by rw [hz]; exact hmem⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_listDedup _)]
  rfl

/-! ### Lemma `lemma:measure_density`, Item 1 (Quantum Discretization) -/

/-- Exact integer count of quanta of size `2⁻¹ ^ E` accumulated for `y` given `n` by step `T` in
`condPrefixBitsTable`. -/
def floorQuanta (n E T : ℕ) (y : List Bool) : ℕ :=
  let progs := ((condPrefixBitsTable (natBits n) T).filter fun py ↦ decide (py.2 = y)).map Prod.fst
  let m := codeMaxLen progs
  if m ≤ E then codeScaledSum progs * 2 ^ (E - m)
  else codeScaledSum progs / 2 ^ (m - E)

/-- `floorQuanta` is primitive recursive in `((n, E), (T, y))`. -/
theorem primrec_floorQuanta :
    Primrec fun arg : (ℕ × ℕ) × (ℕ × List Bool) ↦
      floorQuanta arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  have hcond : PrimrecPred fun z :
      ((ℕ × ℕ) × (ℕ × List Bool)) × (List Bool × List Bool) ↦ z.2.2 = z.1.2.2 :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hprogs : Primrec fun arg : (ℕ × ℕ) × (ℕ × List Bool) ↦
      (condPrefixBitsTable (natBits arg.1.1) arg.2.1).flatMap fun py ↦
        if py.2 = arg.2.2 then [py.1] else [] :=
    Primrec.list_flatMap
      (primrec₂_condPrefixBitsTable.comp
        (primrec_natBits.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
        (Primrec.const []))
  have hm : Primrec fun arg : (ℕ × ℕ) × (ℕ × List Bool) ↦
      codeMaxLen ((condPrefixBitsTable (natBits arg.1.1) arg.2.1).flatMap fun py ↦
        if py.2 = arg.2.2 then [py.1] else []) :=
    primrec_codeMaxLen.comp hprogs
  have hsc : Primrec fun arg : (ℕ × ℕ) × (ℕ × List Bool) ↦
      codeScaledSum ((condPrefixBitsTable (natBits arg.1.1) arg.2.1).flatMap fun py ↦
        if py.2 = arg.2.2 then [py.1] else []) :=
    primrec_codeScaledSum.comp hprogs
  have hE : Primrec fun arg : (ℕ × ℕ) × (ℕ × List Bool) ↦ arg.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hite : Primrec fun arg : (ℕ × ℕ) × (ℕ × List Bool) ↦
      let progs := (condPrefixBitsTable (natBits arg.1.1) arg.2.1).flatMap fun py ↦
        if py.2 = arg.2.2 then [py.1] else []
      if codeMaxLen progs ≤ arg.1.2 then codeScaledSum progs * 2 ^ (arg.1.2 - codeMaxLen progs)
      else codeScaledSum progs / 2 ^ (codeMaxLen progs - arg.1.2) :=
    Primrec.ite (Primrec.nat_le.comp hm hE)
      (Primrec.nat_mul.comp hsc (primrec_two_pow.comp (Primrec.nat_sub.comp hE hm)))
      (Primrec.nat_div.comp hsc (primrec_two_pow.comp (Primrec.nat_sub.comp hm hE)))
  refine hite.of_eq fun arg ↦ ?_
  have heq : ((condPrefixBitsTable (natBits arg.1.1) arg.2.1).flatMap fun py ↦
      if py.2 = arg.2.2 then [py.1] else []) =
      ((condPrefixBitsTable (natBits arg.1.1) arg.2.1).filter
        fun py ↦ decide (py.2 = arg.2.2)).map Prod.fst := by
    induction condPrefixBitsTable (natBits arg.1.1) arg.2.1 with
    | nil => simp
    | cons hd tl ih => by_cases h : hd.2 = arg.2.2 <;> simp [h, ih]
  simp only [floorQuanta, heq]

/-- Real sandwich for `floorQuanta`: `floorQuanta ≤ S * 2^E < floorQuanta + 1`. -/
private theorem floorQuanta_bounds (n E T : ℕ) (y : List Bool) :
    let progs :=
      ((condPrefixBitsTable (natBits n) T).filter fun py ↦ decide (py.2 = y)).map Prod.fst
    let S : ℝ := (progs.map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum
    (floorQuanta n E T y : ℝ) ≤ S * (2 : ℝ) ^ E ∧
      S * (2 : ℝ) ^ E < (floorQuanta n E T y : ℝ) + 1 := by
  intro progs S
  set m := codeMaxLen progs
  have hsc : (codeScaledSum progs : ℝ) = S * (2 : ℝ) ^ m := natCast_codeScaledSum progs
  by_cases hle : m ≤ E
  · have hfq : floorQuanta n E T y = codeScaledSum progs * 2 ^ (E - m) := by
      simp [floorQuanta, progs, m, hle]
    rw [hfq]
    have hEq : ((codeScaledSum progs * 2 ^ (E - m) : ℕ) : ℝ) = S * (2 : ℝ) ^ E := by
      push_cast
      rw [hsc, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [hEq]
    exact ⟨le_rfl, by linarith⟩
  · have hlt : E < m := Nat.lt_of_not_ge hle
    have hfq : floorQuanta n E T y = codeScaledSum progs / 2 ^ (m - E) := by
      simp [floorQuanta, progs, m, hle]
    rw [hfq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - E) := by positivity
    have hratio : (codeScaledSum progs : ℝ) / (2 : ℝ) ^ (m - E) = S * (2 : ℝ) ^ E := by
      rw [hsc, div_eq_iff (ne_of_gt hpos), mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [← hratio]
    have hdiv_le : ((codeScaledSum progs / 2 ^ (m - E) : ℕ) : ℝ) * (2 : ℝ) ^ (m - E) ≤
        (codeScaledSum progs : ℝ) := by
      have : (codeScaledSum progs / 2 ^ (m - E)) * 2 ^ (m - E) ≤ codeScaledSum progs :=
        Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hdiv_lt : (codeScaledSum progs : ℝ) <
        ((codeScaledSum progs / 2 ^ (m - E) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - E) := by
      have hposN : 0 < 2 ^ (m - E) := by positivity
      have hmod : codeScaledSum progs % 2 ^ (m - E) < 2 ^ (m - E) := Nat.mod_lt _ hposN
      have hdm := Nat.div_add_mod (codeScaledSum progs) (2 ^ (m - E))
      have : codeScaledSum progs < (codeScaledSum progs / 2 ^ (m - E) + 1) * 2 ^ (m - E) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      exact_mod_cast this
    constructor
    · exact (le_div_iff₀ hpos).mpr hdiv_le
    · rw [div_lt_iff₀ hpos]
      simpa [Nat.cast_add, Nat.cast_one] using hdiv_lt

/-- Monotonicity of `floorQuanta` in the step `T`. -/
private theorem floorQuanta_mono (n E : ℕ) (y : List Bool) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    floorQuanta n E T₁ y ≤ floorQuanta n E T₂ y := by
  have h1 := (floorQuanta_bounds n E T₁ y).1
  have h2 := (floorQuanta_bounds n E T₂ y).2
  obtain ⟨t2, ht2⟩ := condPrefixBitsTable_prefix (natBits n) h
  have hsum_le :
      ((((condPrefixBitsTable (natBits n) T₁).filter fun py ↦ decide (py.2 = y)).map
          Prod.fst).map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum ≤
      ((((condPrefixBitsTable (natBits n) T₂).filter fun py ↦ decide (py.2 = y)).map
          Prod.fst).map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum := by
    rw [← ht2, List.filter_append, List.map_append, List.map_append, List.sum_append]
    exact le_add_of_nonneg_right (List.sum_nonneg fun _ hx ↦ by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; positivity)
  have hltR : (floorQuanta n E T₁ y : ℝ) < (floorQuanta n E T₂ y : ℝ) + 1 :=
    lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity))) h2
  have hltN : floorQuanta n E T₁ y < floorQuanta n E T₂ y + 1 := by exact_mod_cast hltR
  omega

/-- Candidate stream for quantum allocation at condition `n` and exponent `E`. -/
def quantumCand (n E s : ℕ) : Option (List Bool × ℕ) :=
  (decode (α := (ℕ × List Bool) × ℕ) s).bind fun tyk ↦
    if 1 ≤ tyk.2 ∧ tyk.2 ≤ floorQuanta n E tyk.1.1 tyk.1.2 then some (tyk.1.2, tyk.2)
    else none

/-- Deduplicated prefix-growing table of allocated quanta `(y, k)`. -/
def quantumTable (n E m : ℕ) : List (List Bool × ℕ) :=
  Nat.distinctValues (quantumCand n E) m

/-- `quantumCand` is primitive recursive. -/
theorem primrec₂_quantumCand :
    Primrec₂ fun (nE : ℕ × ℕ) (s : ℕ) ↦ quantumCand nE.1 nE.2 s := by
  have hfq : Primrec fun arg : ((ℕ × ℕ) × ℕ) × ((ℕ × List Bool) × ℕ) ↦
      floorQuanta arg.1.1.1 arg.1.1.2 arg.2.1.1 arg.2.1.2 :=
    primrec_floorQuanta.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have hcond : PrimrecPred fun arg : ((ℕ × ℕ) × ℕ) × ((ℕ × List Bool) × ℕ) ↦
      1 ≤ arg.2.2 ∧ arg.2.2 ≤ floorQuanta arg.1.1.1 arg.1.1.2 arg.2.1.1 arg.2.1.2 :=
    PrimrecPred.and
      (Primrec.nat_le.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) hfq)
  have hbody : Primrec₂ fun (arg : (ℕ × ℕ) × ℕ) (tyk : (ℕ × List Bool) × ℕ) ↦
      if 1 ≤ tyk.2 ∧ tyk.2 ≤ floorQuanta arg.1.1 arg.1.2 tyk.1.1 tyk.1.2 then some (tyk.1.2, tyk.2)
      else none :=
    Primrec₂.mk <| Primrec.ite hcond
      (Primrec.option_some.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.const Option.none)
  exact Primrec₂.mk <| (Primrec.option_bind (Primrec.decode.comp Primrec.snd) hbody).of_eq
    fun _ ↦ rfl

/-- `quantumTable` is primitive recursive in `((n, E), m)`. -/
theorem primrec₂_quantumTable :
    Primrec₂ fun (nE : ℕ × ℕ) (m : ℕ) ↦ quantumTable nE.1 nE.2 m :=
  Primrec.distinctValues primrec₂_quantumCand

/-- Total number of quanta allocated in `quantumTable n E m` never exceeds `2 ^ E`. -/
private theorem length_quantumTable_le (n E m : ℕ) : (quantumTable n E m).length ≤ 2 ^ E := by
  classical
  let Tof : ℕ → ℕ := fun s ↦ ((decode (α := (ℕ × List Bool) × ℕ) s).map fun t ↦ t.1.1).getD 0
  let Tmax := (Finset.range m).sup Tof
  have hmem_le : ∀ p ∈ quantumTable n E m, 1 ≤ p.2 ∧ p.2 ≤ floorQuanta n E Tmax p.1 := by
    intro p hp
    obtain ⟨s, hs, hcs⟩ := Nat.mem_distinctValues.mp hp
    simp only [quantumCand, Option.bind_eq_some_iff] at hcs
    obtain ⟨⟨⟨T, y⟩, k⟩, hdec, hite⟩ := hcs
    split_ifs at hite with hcond
    · cases hite
      have hTof : Tof s = T := by
        simp only [Tof, hdec, Option.map_some, Option.getD_some]
      have hTle : T ≤ Tmax := hTof ▸ Finset.le_sup (f := Tof) (Finset.mem_range.mpr hs)
      exact ⟨hcond.1, hcond.2.trans (floorQuanta_mono n E y hTle)⟩
  let Y : Finset (List Bool) := ((quantumTable n E m).map Prod.fst).toFinset
  have hsub : (quantumTable n E m).toFinset ⊆
      Y.biUnion fun y ↦ (Finset.Icc 1 (floorQuanta n E Tmax y)).map
        ⟨fun k ↦ (y, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hb := hmem_le p hp
    refine Finset.mem_biUnion.mpr ⟨p.1, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · exact Finset.mem_map.mpr ⟨p.2, Finset.mem_Icc.mpr hb, rfl⟩
  have hcard_le : (quantumTable n E m).length ≤ ∑ y ∈ Y, floorQuanta n E Tmax y := by
    have hnd : (quantumTable n E m).Nodup := Nat.nodup_distinctValues (quantumCand n E) m
    rw [← List.toFinset_card_of_nodup hnd]
    calc (quantumTable n E m).toFinset.card
        ≤ (Y.biUnion fun y ↦ (Finset.Icc 1 (floorQuanta n E Tmax y)).map
            ⟨fun k ↦ (y, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Y, ((Finset.Icc 1 (floorQuanta n E Tmax y)).map
            ⟨fun k ↦ (y, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
      _ = ∑ y ∈ Y, floorQuanta n E Tmax y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp
  have hsum_real : (∑ y ∈ Y, (floorQuanta n E Tmax y : ℝ)) ≤ (2 : ℝ) ^ E := by
    have h1 : (∑ y ∈ Y, (floorQuanta n E Tmax y : ℝ)) ≤
        (∑ y ∈ Y,
          ((((condPrefixBitsTable (natBits n) Tmax).filter fun py ↦ decide (py.2 = y)).map
            Prod.fst).map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum) * (2 : ℝ) ^ E := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y _ ↦ (floorQuanta_bounds n E Tmax y).1
    have hle_prob : ∀ y ∈ Y,
        ((((condPrefixBitsTable (natBits n) Tmax).filter fun py ↦ decide (py.2 = y)).map
            Prod.fst).map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum ≤
        condUniversalProbBits (natBits n) y := by
      intro y _
      let progs := ((condPrefixBitsTable (natBits n) Tmax).filter
        fun py ↦ decide (py.2 = y)).map Prod.fst
      have hnd_p : progs.Nodup :=
        List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
          (nodup_map_fst_condPrefixBitsTable (natBits n) Tmax)
      have hprod_p : ∀ p ∈ progs, (condUniversalPrefixBits (natBits n)).Produces p y := by
        intro p hp
        obtain ⟨⟨p', y'⟩, hmem, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hmem', heq⟩ := List.mem_filter.mp hmem
        have hy' : y' = y := of_decide_eq_true heq
        subst hy'
        exact produces_condUniversalPrefixBits_iff_exists_table.mpr ⟨Tmax, hmem'⟩
      rw [condUniversalProbBits_eq, universalProb]
      let fEmb : {w : List Bool // w ∈ progs.toFinset} ↪
          {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y} :=
        ⟨fun a ↦ ⟨a.1, hprod_p a.1 (List.mem_toFinset.mp a.2)⟩,
          fun _ _ h ↦ Subtype.ext (congrArg
            (fun p : {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y} ↦ p.1)
            h)⟩
      let F : Finset {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y} :=
        progs.toFinset.attach.map fEmb
      have hsum_F : (progs.map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum =
          ∑ p ∈ F, (2 : ℝ)⁻¹ ^ p.1.length := by
        rw [Finset.sum_map]
        change (progs.map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum =
          ∑ x ∈ progs.toFinset.attach, (2 : ℝ)⁻¹ ^ x.1.length
        rw [Finset.sum_attach (f := fun w : List Bool ↦ (2 : ℝ)⁻¹ ^ w.length)]
        exact (List.sum_toFinset _ hnd_p).symm
      rw [hsum_F]
      let gEmb : {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y} →
          (condUniversalPrefixBits (natBits n)).haltingSet := fun p ↦ ⟨p.1, y, p.2⟩
      have hgInj : Function.Injective gEmb := fun _ _ h ↦
        Subtype.ext (congrArg (fun z : (condUniversalPrefixBits (natBits n)).haltingSet ↦ z.1) h)
      have hsum_y : Summable fun p : {p : List Bool //
          (condUniversalPrefixBits (natBits n)).Produces p y} ↦ (2 : ℝ)⁻¹ ^ p.1.length :=
        (isPrefixFree_condUniversalPrefixBits (natBits n)).summable_two_inv_pow_length
          |>.comp_injective hgInj
      exact hsum_y.sum_le_tsum F (fun _ _ ↦ by positivity)
    have hsum_one :
        (∑ y ∈ Y,
          ((((condPrefixBitsTable (natBits n) Tmax).filter fun py ↦ decide (py.2 = y)).map
            Prod.fst).map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum) ≤ 1 :=
      (Finset.sum_le_sum hle_prob).trans
        (((summable_condUniversalProbBits (natBits n)).sum_le_tsum Y
          (fun y _ ↦ condUniversalProbBits_nonneg _ y)).trans
          (tsum_condUniversalProbBits_le_one (natBits n)))
    calc (∑ y ∈ Y, (floorQuanta n E Tmax y : ℝ))
        ≤ (∑ y ∈ Y,
            ((((condPrefixBitsTable (natBits n) Tmax).filter fun py ↦ decide (py.2 = y)).map
              Prod.fst).map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum) * (2 : ℝ) ^ E := h1
      _ ≤ 1 * (2 : ℝ) ^ E := mul_le_mul_of_nonneg_right hsum_one (by positivity)
      _ = (2 : ℝ) ^ E := one_mul _
  have hsum_nat : ∑ y ∈ Y, floorQuanta n E Tmax y ≤ 2 ^ E := by exact_mod_cast hsum_real
  exact hcard_le.trans hsum_nat

private def pairToBitPair (yk : List Bool × ℕ) : List Bool :=
  bitPair yk.1 (natBits yk.2)

private theorem primrec_pairToBitPair : Primrec pairToBitPair :=
  primrec₂_bitPair.comp Primrec.fst (primrec_natBits.comp Primrec.snd)

private theorem primrec_quantumTable_entry :
    Primrec fun arg : (ℕ × ℕ) × (ℕ × ℕ) ↦
      pairToBitPair
        ((((quantumTable arg.1.1 arg.1.2 arg.2.1).drop arg.2.2).head?).getD ([], 0)) := by
  have htab : Primrec fun arg : (ℕ × ℕ) × (ℕ × ℕ) ↦ quantumTable arg.1.1 arg.1.2 arg.2.1 :=
    primrec₂_quantumTable.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hdrop : Primrec fun arg : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (quantumTable arg.1.1 arg.1.2 arg.2.1).drop arg.2.2 :=
    Primrec.list_drop.comp (Primrec.snd.comp Primrec.snd) htab
  have hget : Primrec fun arg : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (((quantumTable arg.1.1 arg.1.2 arg.2.1).drop arg.2.2).head?).getD ([], 0) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp hdrop) (Primrec.const ([], 0))
  exact primrec_pairToBitPair.comp hget

private theorem primrec_quantumDec_post :
    Primrec fun arg : List Bool × ℕ ↦
      pairToBitPair ((((quantumTable arg.1.length.size arg.1.length arg.2).drop
        (bitsToNat arg.1)).head?).getD ([], 0)) := by
  have hsz : Primrec fun k : ℕ ↦ k.size :=
    (Primrec.list_length.comp primrec_natBits).of_eq fun k ↦ by simp
  have hE : Primrec fun arg : List Bool × ℕ ↦ arg.1.length :=
    Primrec.list_length.comp Primrec.fst
  exact primrec_quantumTable_entry.comp
    (Primrec.pair (Primrec.pair (hsz.comp hE) hE)
      (Primrec.pair Primrec.snd (primrec_bitsToNat.comp Primrec.fst)))

/-- **Lemma `lemma:measure_density`, Item 1 (sharp `K`-form)** (`arXiv:2605.16261`, §4.1):
there exists `c : ℕ` such that whenever `K(y | n) + c ≤ 2^n`,
`m(y | n) ≤ 2^c · |T_n(y)| · 2^{-2^n}`. -/
theorem exists_condUniversalProbBits_le_extSet_mul :
    ∃ c : ℕ, ∀ (n : ℕ) (y : List Bool),
      (condUniversalPrefixBits (natBits n)).complexity y + c ≤ 2 ^ n →
      condUniversalProbBits (natBits n) y ≤
        (2 : ℝ) ^ c * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) := by
  let waitQ : ((ℕ × ℕ) × ℕ) →. ℕ := fun arg ↦
    Nat.rfind fun m ↦ Part.some (decide (arg.2 < (quantumTable arg.1.1 arg.1.2 m).length))
  have hwaitQ : Partrec waitQ := by
    refine Partrec.rfind ?_
    exact (primrec_decide_of_pred (Primrec.nat_lt.comp
      (Primrec.snd.comp Primrec.fst)
      (Primrec.list_length.comp
        (primrec₂_quantumTable.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))).to_comp
  let quantumDec : List Bool →. List Bool := fun q ↦
    let E := q.length
    let n := E.size
    let r := bitsToNat q
    (waitQ ((n, E), r)).map fun m ↦
      pairToBitPair ((((quantumTable n E m).drop r).head?).getD ([], 0))
  have hquantumDec : Partrec quantumDec := by
    have hsz : Primrec fun k : ℕ ↦ k.size :=
      (Primrec.list_length.comp primrec_natBits).of_eq fun k ↦ by simp
    have harg : Primrec fun q : List Bool ↦ ((q.length.size, q.length), bitsToNat q) :=
      Primrec.pair (Primrec.pair (hsz.comp Primrec.list_length) Primrec.list_length)
        primrec_bitsToNat
    exact Partrec.map (hwaitQ.comp harg.to_comp) primrec_quantumDec_post.to_comp.to₂
  obtain ⟨c_q, hc_q⟩ := exists_complexity_baseV_le_of_partrec hquantumDec
  let c₀ := max c_q 1
  refine ⟨2 * c₀ + 2, fun n y hKn ↦ ?_⟩
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have : 2 ^ 0 = 1 := rfl
    omega
  have hcq_lt : c₀ < 2 ^ (n - 1) := by
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  set E := 2 ^ n - c₀
  have hE_size : E.size = n := by
    apply le_antisymm
    · exact Nat.size_le.mpr (by omega : E < 2 ^ n)
    · by_contra hlt
      have hle' : E < 2 ^ (n - 1) := Nat.size_le.mp (by omega)
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      omega
  -- For every `k ≥ 1` with `k < m(y | n) * 2^E`, `natBits k ∈ extSet n y`:
  have hk_mem : ∀ k : ℕ, 1 ≤ k → (k : ℝ) < condUniversalProbBits (natBits n) y * (2 : ℝ) ^ E →
      natBits k ∈ extSet n y := by
    intro k hk1 hklt
    -- Pick a step `T` where partial sum of `condPrefixBitsTable (natBits n) T` exceeds `k * 2⁻¹^E`:
    have hk_div : (k : ℝ) * (2 : ℝ)⁻¹ ^ E < condUniversalProbBits (natBits n) y := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
      have hinv : (2 : ℝ)⁻¹ ^ E = ((2 : ℝ) ^ E)⁻¹ := inv_pow 2 E
      rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ hpos]
      exact hklt
    have hex_T : ∃ T : ℕ, k ≤ floorQuanta n E T y := by
      let gEmb : {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y} →
          (condUniversalPrefixBits (natBits n)).haltingSet := fun p ↦ ⟨p.1, y, p.2⟩
      have hgInj : Function.Injective gEmb := fun _ _ h ↦
        Subtype.ext (congrArg (fun z : (condUniversalPrefixBits (natBits n)).haltingSet ↦ z.1) h)
      have hsum : Summable fun p : {p : List Bool //
          (condUniversalPrefixBits (natBits n)).Produces p y} ↦ (2 : ℝ)⁻¹ ^ p.1.length :=
        (isPrefixFree_condUniversalPrefixBits (natBits n)).summable_two_inv_pow_length
          |>.comp_injective hgInj
      have hhas := hsum.hasSum
      rw [HasSum] at hhas
      have hlt_tsum : (k : ℝ) * (2 : ℝ)⁻¹ ^ E <
          ∑' p : {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y},
            (2 : ℝ)⁻¹ ^ p.1.length := by
        simpa [condUniversalProbBits_eq, universalProb] using hk_div
      have hnhds : Set.Ioi ((k : ℝ) * (2 : ℝ)⁻¹ ^ E) ∈
          𝓝 (∑' p : {p : List Bool // (condUniversalPrefixBits (natBits n)).Produces p y},
            (2 : ℝ)⁻¹ ^ p.1.length) := Ioi_mem_nhds hlt_tsum
      obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (hhas.eventually hnhds)
      have hFgt : (k : ℝ) * (2 : ℝ)⁻¹ ^ E < ∑ p ∈ F, (2 : ℝ)⁻¹ ^ p.1.length := hF F le_rfl
      have hex_each : ∀ p ∈ F, ∃ T, (p.1, y) ∈ condPrefixBitsTable (natBits n) T := fun p _ ↦
        produces_condUniversalPrefixBits_iff_exists_table.mp p.2
      choose Tof hTof using hex_each
      let Tmax := F.sup fun p ↦ if hp : p ∈ F then Tof p hp else 0
      refine ⟨Tmax, ?_⟩
      -- Every `p ∈ F` appears in `progs Tmax`:
      let progs := ((condPrefixBitsTable (natBits n) Tmax).filter
        fun py ↦ decide (py.2 = y)).map Prod.fst
      have hnd_p : progs.Nodup :=
        List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
          (nodup_map_fst_condPrefixBitsTable (natBits n) Tmax)
      have hF_sub : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ progs.toFinset := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
        rw [List.mem_toFinset]
        have hleT : Tof p hp ≤ Tmax := by
          have := Finset.le_sup (f := fun p ↦ if hp : p ∈ F then Tof p hp else 0) hp
          simpa [hp] using this
        have hmemT : (p.1, y) ∈ condPrefixBitsTable (natBits n) Tmax :=
          (condPrefixBitsTable_prefix (natBits n) hleT).subset (hTof p hp)
        exact List.mem_map.mpr ⟨(p.1, y), List.mem_filter.mpr ⟨hmemT, by simp⟩, rfl⟩
      have hS_ge : ∑ p ∈ F, (2 : ℝ)⁻¹ ^ p.1.length ≤
          (progs.map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum := by
        rw [← List.sum_toFinset _ hnd_p]
        have hmap : ∑ p ∈ F, (2 : ℝ)⁻¹ ^ p.1.length =
            ∑ w ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩, (2 : ℝ)⁻¹ ^ w.length := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ by positivity
      have hfq_gt := (floorQuanta_bounds n E Tmax y).2
      have hkl : (k : ℝ) < (floorQuanta n E Tmax y : ℝ) + 1 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
        have hmul : (k : ℝ) < (progs.map fun w ↦ (2 : ℝ)⁻¹ ^ w.length).sum * (2 : ℝ) ^ E := by
          have := lt_of_lt_of_le hFgt hS_ge
          have h1 := mul_lt_mul_of_pos_right this hpos
          have hinv : (2 : ℝ)⁻¹ ^ E * (2 : ℝ) ^ E = 1 := by
            rw [inv_pow, inv_mul_cancel₀ (ne_of_gt hpos)]
          rwa [mul_assoc, hinv, mul_one] at h1
        exact lt_trans hmul hfq_gt
      have hklN : k < floorQuanta n E Tmax y + 1 := by exact_mod_cast hkl
      omega
    obtain ⟨T, hT⟩ := hex_T
    let s := encode ((T, y), k)
    have hmemQ : (y, k) ∈ quantumTable n E (s + 1) := by
      refine Nat.mem_distinctValues.mpr ⟨s, Nat.lt_succ_self s, ?_⟩
      simp [quantumCand, s, encodek, hk1, hT]
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmemQ
    have hr_bound : r < 2 ^ E := lt_of_lt_of_le hr_lt (length_quantumTable_le n E (s + 1))
    have hrbits_le : (natBits r).length ≤ E := by
      rw [length_natBits]
      exact Nat.size_le.mpr hr_bound
    let q : List Bool := natBits r ++ List.replicate (E - (natBits r).length) false
    have hq_len : q.length = E := by
      simp only [q, List.length_append, List.length_replicate]; omega
    have hq_val : bitsToNat q = r := by
      rw [bitsToNat_eq, List.foldr_append]
      have hzero : (List.replicate (E - (natBits r).length) false).foldr Nat.bit 0 = 0 := by
        induction (E - (natBits r).length) with
        | zero => rfl
        | succ t ih => simp [List.replicate_succ, ih]
      rw [hzero, ← bitsToNat_eq, bitsToNat_natBits]
    have hex_m : ∃ m, r < (quantumTable n E m).length := ⟨s + 1, hr_lt⟩
    let m₀ := Nat.find hex_m
    have hm₀_lt : r < (quantumTable n E m₀).length := Nat.find_spec hex_m
    have hm₀_eq : (quantumTable n E m₀)[r]? = some (y, k) := by
      have hm₀_le : m₀ ≤ s + 1 := Nat.find_min' hex_m hr_lt
      obtain ⟨tail, htail⟩ := Nat.distinctValues_prefix (quantumCand n E) hm₀_le
      have h1 : (quantumTable n E (s + 1))[r]? = some (y, k) := by
        rw [List.getElem?_eq_getElem hr_lt, hr_eq]
      have h2 : (quantumTable n E (s + 1))[r]? = (quantumTable n E m₀)[r]? := by
        change (Nat.distinctValues (quantumCand n E) (s + 1))[r]? =
          (Nat.distinctValues (quantumCand n E) m₀)[r]?
        have hr_m₀ : r < (Nat.distinctValues (quantumCand n E) m₀).length := hm₀_lt
        rw [← htail, List.getElem?_append_left hr_m₀]
      exact h2.symm.trans h1
    have hwait_mem : m₀ ∈ waitQ ((n, E), r) := by
      refine (Nat.mem_rfind
        (p := fun m ↦ Part.some (decide (r < (quantumTable n E m).length)))
        (n := m₀)).mpr ?_
      refine ⟨by simp [hm₀_lt], fun {j} hj ↦ ?_⟩
      rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
      exact Nat.find_min hex_m hj
    have hmemd : bitPair y (natBits k) ∈ quantumDec q := by
      simp only [quantumDec, Part.mem_map_iff, hq_len, hE_size, hq_val]
      exact ⟨m₀, hwait_mem, by simp [pairToBitPair, List.head?_drop, hm₀_eq]⟩
    have hcz := hc_q q (bitPair y (natBits k)) hmemd
    rw [hq_len] at hcz
    change baseV.complexity (bitPair y (natBits k)) ≤ 2 ^ n
    omega
  -- Count `k ∈ [1, Nat.ceil α - 1]` where `α = m(y | n) * 2^E ≥ 2`:
  set α := condUniversalProbBits (natBits n) y * (2 : ℝ) ^ E
  have hα_ge : (2 : ℝ) ≤ α := by
    have hprob := (cond_levin_coding_bits.choose_spec (natBits n) y).1
    have hK_le : (condUniversalPrefixBits (natBits n)).complexity y + 1 ≤ E := by omega
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤
        (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y * (2 : ℝ) ^ E := by
      have hsplit : E = (condUniversalPrefixBits (natBits n)).complexity y +
          (E - (condUniversalPrefixBits (natBits n)).complexity y) := by omega
      conv_rhs => rw [hsplit, pow_add]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y * (2 : ℝ) ^ E := hpow
      _ ≤ condUniversalProbBits (natBits n) y * (2 : ℝ) ^ E :=
        mul_le_mul_of_nonneg_right hprob (by positivity)
  set k₀ := Nat.ceil α - 1
  have hk₀_real : α / 2 ≤ (k₀ : ℝ) := by
    have hceil_ge : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
    have hceil_pos : 1 ≤ Nat.ceil α := by
      have : (1 : ℝ) < (Nat.ceil α : ℝ) := by linarith
      exact_mod_cast this.le
    have hcast : (k₀ : ℝ) = (Nat.ceil α : ℝ) - 1 := by
      dsimp only [k₀]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  have hk₀_sub : (Finset.Icc 1 k₀).image natBits ⊆ (finite_extSet n y).toFinset := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hk1, hkle⟩ := Finset.mem_Icc.mp hk
    rw [(finite_extSet n y).mem_toFinset]
    have hklt : (k : ℝ) < α := by
      have hceil_pos : 1 ≤ Nat.ceil α := by
        have : (1 : ℝ) < (Nat.ceil α : ℝ) := by linarith [Nat.le_ceil α]
        exact_mod_cast this.le
      have hk_lt_ceil : k < Nat.ceil α := by omega
      exact Nat.lt_ceil.mp hk_lt_ceil
    exact hk_mem k hk1 hklt
  have hcard : k₀ ≤ (extSet n y).ncard := by
    have h1 := Finset.card_le_card hk₀_sub
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congrArg bitsToNat h; simpa using this)] at h1
    rw [Nat.card_Icc] at h1
    rw [Set.ncard_eq_toFinset_card _ (finite_extSet n y)]
    omega
  have hcard_real : α / 2 ≤ ((extSet n y).ncard : ℝ) :=
    hk₀_real.trans (by exact_mod_cast hcard)
  -- Rearrange `m(y | n) * 2^E / 2 ≤ |T_n(y)|` to `m(y | n) ≤ 2^(2c₀ + 2) * |T_n(y)| * 2⁻¹^(2^n)`:
  have hE_eq : (2 : ℝ) ^ (2 ^ n) = (2 : ℝ) ^ E * (2 : ℝ) ^ c₀ := by
    rw [← pow_add, show E + c₀ = 2 ^ n by omega]
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hmul : condUniversalProbBits (natBits n) y * (2 : ℝ) ^ (2 ^ n) ≤
      (2 : ℝ) ^ (2 * c₀ + 2) * ((extSet n y).ncard : ℝ) := by
    have hstep1 : condUniversalProbBits (natBits n) y * (2 : ℝ) ^ E ≤
        2 * ((extSet n y).ncard : ℝ) := by linarith
    have hstep2 : condUniversalProbBits (natBits n) y * (2 : ℝ) ^ (2 ^ n) ≤
        2 * (2 : ℝ) ^ c₀ * ((extSet n y).ncard : ℝ) := by
      rw [hE_eq, ← mul_assoc]
      calc condUniversalProbBits (natBits n) y * (2 : ℝ) ^ E * (2 : ℝ) ^ c₀
          ≤ 2 * ((extSet n y).ncard : ℝ) * (2 : ℝ) ^ c₀ :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = 2 * (2 : ℝ) ^ c₀ * ((extSet n y).ncard : ℝ) := by ring
    have hpow_le : 2 * (2 : ℝ) ^ c₀ ≤ (2 : ℝ) ^ (2 * c₀ + 2) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ c₀ = (2 : ℝ) ^ (c₀ + 1) by rw [pow_succ']]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact hstep2.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
  calc condUniversalProbBits (natBits n) y
      = condUniversalProbBits (natBits n) y * (2 : ℝ) ^ (2 ^ n) * (2 : ℝ)⁻¹ ^ (2 ^ n) := by
        rw [mul_assoc, inv_pow, mul_inv_cancel₀ (ne_of_gt hpos_pow), mul_one]
    _ ≤ (2 : ℝ) ^ (2 * c₀ + 2) * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)

private theorem two_mul_size_le_add_four' (m : ℕ) : 2 * m.size ≤ m + 4 := by
  by_cases hm : m ≤ 8
  · interval_cases m <;> decide
  · have hge : 4 ≤ m.size := by
      by_contra hlt
      have := Nat.size_le.mp (show m.size ≤ 3 by omega)
      omega
    have hpow : 2 ^ (m.size - 1) ≤ m := Nat.le_of_not_lt fun hlt ↦ by
      have := Nat.size_le.mpr hlt; omega
    have hlin : ∀ s : ℕ, 4 ≤ s → 2 * s ≤ 2 ^ (s - 1) + 4 := by
      intro s hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
      induction k with
      | zero => decide
      | succ k ih =>
        have := ih (by omega)
        have h2 : 2 ^ (k + 1 + 4 - 1) = 2 * 2 ^ (k + 4 - 1) := by
          rw [show k + 1 + 4 - 1 = (k + 4 - 1) + 1 by omega, pow_succ']
        have hpos : 4 ≤ 2 ^ (k + 4 - 1) :=
          (by decide : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
    exact (hlin m.size hge).trans (by omega)

/-- **Lemma `lemma:measure_density`, Item 1 (length-bound form)** (`arXiv:2605.16261`, §4.1):
there exists `c : ℕ` such that whenever `2 * |y| + c ≤ 2^n`,
`m(y | n) ≤ 2^c · |T_n(y)| · 2^{-2^n}`. -/
theorem exists_condUniversalProbBits_le_extSet_mul_of_length_lt :
    ∃ c : ℕ, ∀ (n : ℕ) (y : List Bool),
      2 * y.length + c ≤ 2 ^ n →
      condUniversalProbBits (natBits n) y ≤
        (2 : ℝ) ^ c * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) := by
  obtain ⟨c₁, h₁⟩ := exists_condUniversalProbBits_le_extSet_mul
  obtain ⟨c_pref, _, _, _, hpref⟩ := prefix_basic_properties_bits
  obtain ⟨c_id, hc_id⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun (_ : List Bool) (p : List Bool) ↦ Part.some p) (Partrec.some.comp Computable.snd)
  have htwo_sz : ∀ m : ℕ, 2 * m.size ≤ m + 4 := two_mul_size_le_add_four'
  let c := 2 * c_id + c_pref + c₁ + 8
  refine ⟨c, fun n y hlen ↦ ?_⟩
  have hcb : (condBaseV (natBits n)).complexity y ≤ y.length + c_id :=
    hc_id (natBits n) y y (Part.mem_some y)
  have hK1 := hpref y (natBits n)
  have hsz := htwo_sz ((condBaseV (natBits n)).complexity y)
  have hK : (condUniversalPrefixBits (natBits n)).complexity y + c₁ ≤ 2 ^ n := by
    dsimp only [c] at hlen; omega
  have hres := h₁ n y hK
  have hpow : (2 : ℝ) ^ c₁ ≤ (2 : ℝ) ^ c :=
    pow_le_pow_right₀ (by norm_num) (by dsimp only [c]; omega)
  calc condUniversalProbBits (natBits n) y
      ≤ (2 : ℝ) ^ c₁ * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) := hres
    _ ≤ (2 : ℝ) ^ c * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)

/-! ### Lemma `lemma:measure_density`, Item 2 (Relaxed Semimeasure Upper Bound) -/

/-- Primitive recursive count of extensions in `baseVTable T` with complexity `≤ 2^n + δ`. -/
def relaxExtCountBefore (n δ T : ℕ) (y : List Bool) : ℕ :=
  (listDedup (((baseVTable T).filter
    fun p ↦ decide (p.2 ≤ 2 ^ n + δ ∧ bitPair y (bitSnd p.1) = p.1)).map
      fun p ↦ bitSnd p.1)).length

/-- `relaxExtCountBefore` is primitive recursive. -/
theorem primrec_relaxExtCountBefore :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × List Bool ↦
      relaxExtCountBefore arg.1.1.1 arg.1.1.2 arg.1.2 arg.2 := by
  have hbound : Primrec fun arg : (((ℕ × ℕ) × ℕ) × List Bool) × (List Bool × ℕ) ↦
      2 ^ arg.1.1.1.1 + arg.1.1.1.2 :=
    Primrec.nat_add.comp
      (primrec_two_pow.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hcond : PrimrecPred fun z : (((ℕ × ℕ) × ℕ) × List Bool) × (List Bool × ℕ) ↦
      z.2.2 ≤ 2 ^ z.1.1.1.1 + z.1.1.1.2 ∧ bitPair z.1.2 (bitSnd z.2.1) = z.2.1 :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) hbound)
      (Primrec.eq.comp
        (primrec₂_bitPair.comp (Primrec.snd.comp Primrec.fst)
          (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd))
  have hflat : Primrec fun arg : ((ℕ × ℕ) × ℕ) × List Bool ↦
      (baseVTable arg.1.2).flatMap fun p ↦
        if p.2 ≤ 2 ^ arg.1.1.1 + arg.1.1.2 ∧ bitPair arg.2 (bitSnd p.1) = p.1 then [bitSnd p.1]
        else [] :=
    Primrec.list_flatMap
      (primrec_baseVTable.comp (Primrec.snd.comp Primrec.fst))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  exact (Primrec.list_length.comp (primrec_listDedup.comp hflat)).of_eq fun arg ↦ by
    dsimp only [relaxExtCountBefore]
    congr 2
    induction baseVTable arg.1.2 with
    | nil => simp
    | cons hd tl ih =>
      by_cases h : hd.2 ≤ 2 ^ arg.1.1.1 + arg.1.1.2 ∧ bitPair arg.2 (bitSnd hd.1) = hd.1 <;>
        simp [h, ih]

/-- **Lemma `lemma:measure_density`, Item 2** (`arXiv:2605.16261`, §4.1):
there exists `c : ℕ` such that for all `n, δ : ℕ` and every `y : List Bool`,
`|T^δ_n(y)| · 2^{-(2^n + 2δ + c)} ≤ m(y | n)`. -/
theorem exists_extSetRelax_mul_le_condUniversalProbBits :
    ∃ c : ℕ, ∀ (n δ : ℕ) (y : List Bool),
      ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + 2 * δ + c) ≤
        condUniversalProbBits (natBits n) y := by
  -- Define lower-semicomputable conditional semimeasure `μ (bitPair (natBits n) (natBits δ)) y`:
  let μ : List Bool → List Bool → ℝ := fun nd y ↦
    let n := bitsToNat (bitFst nd)
    let δ := bitsToNat (bitSnd nd)
    ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1)
  have hnonneg : ∀ nd y, 0 ≤ μ nd y := fun _ _ ↦ by positivity
  -- Semimeasure sum bound `∑' y, μ nd y ≤ 1`:
  have hsum_le : ∀ nd, Summable (μ nd) ∧ ∑' y, μ nd y ≤ 1 := by
    intro nd
    set n := bitsToNat (bitFst nd)
    set δ := bitsToNat (bitSnd nd)
    have hfin_tot : ({z : List Bool | baseV.complexity z ≤ 2 ^ n + δ}).Finite ∧
        ({z : List Bool | baseV.complexity z ≤ 2 ^ n + δ}).ncard < 2 ^ (2 ^ n + δ + 1) := by
      have hlt := baseV.encard_setOf_ecomplexity_le_lt Function.injective_id (2 ^ n + δ)
      have heq : {z : List Bool | baseV.complexity z ≤ 2 ^ n + δ} =
          {z : List Bool | baseV.ecomplexity z ≤ ((2 ^ n + δ : ℕ) : ℕ∞)} := by
        ext z
        simp only [Set.mem_ofPred_eq, ← natCast_complexity_baseV, Nat.cast_le]
      rw [heq]
      exact Set.encard_lt_coe_iff_finite_ncard_lt.mp hlt
    have hfin_part : ∀ F : Finset (List Bool), ∑ y ∈ F, μ nd y ≤ 1 := by
      intro F
      have hcard_sum : ∑ y ∈ F, (extSetRelax n δ y).ncard ≤ 2 ^ (2 ^ n + δ + 1) := by
        let G : List Bool → Finset (List Bool) := fun y ↦
          ((finite_and_ncard_extSetRelax_lt n δ y).1.toFinset).image (bitPair y)
        have hdisj : Set.PairwiseDisjoint (↑F : Set (List Bool)) G := by
          intro y₁ _ y₂ _ hne
          refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
          obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hz₁
          obtain ⟨s₂, -, heq⟩ := Finset.mem_image.mp hz₂
          exact hne (Prod.mk.inj (bitPair_injective heq)).1.symm
        have hsub : F.biUnion G ⊆ hfin_tot.1.toFinset := by
          intro z hz
          obtain ⟨y, _, hz'⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz'
          rw [hfin_tot.1.mem_toFinset]
          exact (finite_and_ncard_extSetRelax_lt n δ y).1.mem_toFinset.mp hs
        have hG_card : ∀ y, (G y).card = (extSetRelax n δ y).ncard := fun y ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (bitPair_injective h)).2)]
          exact (Set.ncard_eq_toFinset_card _ (finite_and_ncard_extSetRelax_lt n δ y).1).symm
        calc ∑ y ∈ F, (extSetRelax n δ y).ncard
            = ∑ y ∈ F, (G y).card := Finset.sum_congr rfl fun y _ ↦ (hG_card y).symm
          _ = (F.biUnion G).card := (Finset.card_biUnion hdisj).symm
          _ ≤ hfin_tot.1.toFinset.card := Finset.card_le_card hsub
          _ = ({z : List Bool | baseV.complexity z ≤ 2 ^ n + δ}).ncard :=
            (Set.ncard_eq_toFinset_card _ hfin_tot.1).symm
          _ ≤ 2 ^ (2 ^ n + δ + 1) := hfin_tot.2.le
      calc ∑ y ∈ F, μ nd y
          = (∑ y ∈ F, ((extSetRelax n δ y).ncard : ℝ)) * (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) := by
            rw [Finset.sum_mul]
        _ ≤ ((2 ^ (2 ^ n + δ + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sum) (by positivity)
        _ = 1 := by
            push_cast
            rw [inv_pow, mul_inv_cancel₀ (by positivity)]
    have hs : Summable (μ nd) := summable_of_sum_le (hnonneg nd) hfin_part
    exact ⟨hs, hs.tsum_le_of_sum_le hfin_part⟩
  -- Lower semicomputability of `μ`:
  have hμ_lsc : IsCondLowerSemicomputable μ := by
    let num : (List Bool × List Bool) → ℕ → ℕ := fun ndy T ↦
      relaxExtCountBefore (bitsToNat (bitFst ndy.1)) (bitsToNat (bitSnd ndy.1)) T ndy.2
    let den : (List Bool × List Bool) → ℕ → ℕ := fun ndy _ ↦
      2 ^ (2 ^ bitsToNat (bitFst ndy.1) + bitsToNat (bitSnd ndy.1) + 1)
    have hnum : Computable₂ num :=
      (primrec_relaxExtCountBefore.comp <|
        Primrec.pair
          (Primrec.pair
            (Primrec.pair (primrec_bitsToNat.comp (primrec_bitFst.comp
              (Primrec.fst.comp Primrec.fst)))
              (primrec_bitsToNat.comp (primrec_bitSnd.comp (Primrec.fst.comp Primrec.fst))))
            Primrec.snd)
          (Primrec.snd.comp Primrec.fst)).to_comp.to₂
    have hden : Computable₂ den :=
      (primrec_two_pow.comp <| Primrec.succ.comp <| Primrec.nat_add.comp
        (primrec_two_pow.comp (primrec_bitsToNat.comp
          (primrec_bitFst.comp (Primrec.fst.comp Primrec.fst))))
        (primrec_bitsToNat.comp
          (primrec_bitSnd.comp (Primrec.fst.comp Primrec.fst)))).to_comp.to₂
    have hcount_eq : ∀ (n δ T : ℕ) (y : List Bool),
        relaxExtCountBefore n δ T y =
          ({s : List Bool | ∃ k ≤ 2 ^ n + δ, (bitPair y s, k) ∈ baseVTable T}).ncard := by
      intro n δ T y
      let L := listDedup (((baseVTable T).filter
        fun p ↦ decide (p.2 ≤ 2 ^ n + δ ∧ bitPair y (bitSnd p.1) = p.1)).map fun p ↦ bitSnd p.1)
      have hset : {s : List Bool | ∃ k ≤ 2 ^ n + δ, (bitPair y s, k) ∈ baseVTable T} =
          ↑L.toFinset := by
        ext s
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, L, mem_listDedup,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨k, hk, hmem⟩
          exact ⟨(bitPair y s, k), ⟨hmem, hk, by simp⟩, by simp⟩
        · rintro ⟨⟨z, k⟩, ⟨hmem, hk, hz⟩, rfl⟩
          exact ⟨k, hk, by rw [hz]; exact hmem⟩
      rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_listDedup _)]
      rfl
    have hmono : ∀ ndy, Monotone fun T ↦ (num ndy T : ℝ) / (den ndy T : ℝ) := by
      intro ⟨nd, y⟩ T₁ T₂ hT
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [num]
      rw [hcount_eq, hcount_eq]
      have hsub_s : {s : List Bool | ∃ k ≤ 2 ^ bitsToNat (bitFst nd) + bitsToNat (bitSnd nd),
            (bitPair y s, k) ∈ baseVTable T₁} ⊆
          {s : List Bool | ∃ k ≤ 2 ^ bitsToNat (bitFst nd) + bitsToNat (bitSnd nd),
            (bitPair y s, k) ∈ baseVTable T₂} := fun _ ⟨k, hk, hm⟩ ↦
        ⟨k, hk, (baseVTable_prefix hT).subset hm⟩
      have hfin_s : ({s : List Bool | ∃ k ≤ 2 ^ bitsToNat (bitFst nd) + bitsToNat (bitSnd nd),
            (bitPair y s, k) ∈ baseVTable T₂}).Finite :=
        (finite_and_ncard_extSetRelax_lt _ _ _).1.subset fun _ ⟨_, hk, hm⟩ ↦
          (complexity_le_of_mem_baseVTable hm).trans hk
      exact_mod_cast Set.ncard_le_ncard hsub_s hfin_s
    have htend : ∀ ndy,
        Tendsto (fun T ↦ (num ndy T : ℝ) / (den ndy T : ℝ)) atTop (𝓝 (μ ndy.1 ndy.2)) := by
      intro ⟨nd, y⟩
      set n := bitsToNat (bitFst nd)
      set δ := bitsToNat (bitSnd nd)
      have hfin := (finite_and_ncard_extSetRelax_lt n δ y).1
      -- Eventually `num (nd, y) T = (extSetRelax n δ y).ncard`:
      have hex_each : ∀ s ∈ hfin.toFinset,
          ∃ T, ∃ k ≤ 2 ^ n + δ, (bitPair y s, k) ∈ baseVTable T := fun s hs ↦
        exists_mem_baseVTable_of_complexity_le (hfin.mem_toFinset.mp hs)
      choose Tof hTof using hex_each
      let Tmax := hfin.toFinset.sup fun s ↦ if hs : s ∈ hfin.toFinset then Tof s hs else 0
      have hev : ∀ T ≥ Tmax, (num (nd, y) T : ℝ) / (den (nd, y) T : ℝ) = μ nd y := by
        intro T hT
        have hset : {s : List Bool | ∃ k ≤ 2 ^ n + δ, (bitPair y s, k) ∈ baseVTable T} =
            extSetRelax n δ y := by
          ext s
          constructor
          · rintro ⟨k, hk, hm⟩; exact (complexity_le_of_mem_baseVTable hm).trans hk
          · intro hs
            have hmem : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr hs
            obtain ⟨k, hk, hm⟩ := hTof s hmem
            have hle : Tof s hmem ≤ Tmax := by
              have := Finset.le_sup (f := fun s ↦ if hs : s ∈ hfin.toFinset then Tof s hs else 0)
                hmem
              simpa [hmem] using this
            exact ⟨k, hk, (baseVTable_prefix (hle.trans hT)).subset hm⟩
        dsimp only [num, den, μ]
        rw [hcount_eq, hset]
        push_cast
        rw [div_eq_mul_inv, inv_pow]
      exact tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨Tmax, fun T hT ↦ (hev T hT).symm⟩)
    exact isLowerSemicomputable_of_computable_monotone_tendsto hnum hden
      (fun _ _ ↦ Nat.two_pow_pos _) hmono htend
  obtain ⟨c₁, h₁⟩ := exists_mul_condUniversalProbBits_ge hnonneg (fun nd ↦ (hsum_le nd).1)
    (fun nd ↦ (hsum_le nd).2) hμ_lsc
  obtain ⟨c₂, h₂⟩ := cond_levin_coding_bits
  obtain ⟨c₃, h₃⟩ := exists_complexity_condUniversalPrefixBits_triangle
  -- Bound `K(bitPair (natBits n) (natBits δ) | natBits n) ≤ δ + c₄`:
  obtain ⟨c_pref, _, _, _, hpref⟩ := prefix_basic_properties_bits
  obtain ⟨c_pair, hc_pair⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun nb db ↦ Part.some (bitPair nb db))
    (Partrec.some.comp primrec₂_bitPair.to_comp)
  have htwo_sz : ∀ m : ℕ, 2 * m.size ≤ m + 4 := two_mul_size_le_add_four'
  let c₄ := 2 * c_pair + c_pref + 10
  have hKnd : ∀ n δ : ℕ,
      (condUniversalPrefixBits (natBits n)).complexity (bitPair (natBits n) (natBits δ)) ≤
        δ + c₄ := by
    intro n δ
    have hcb : (condBaseV (natBits n)).complexity (bitPair (natBits n) (natBits δ)) ≤
        (natBits δ).length + c_pair := hc_pair (natBits n) (natBits δ) _ (Part.mem_some _)
    rw [length_natBits] at hcb
    have hK := hpref (bitPair (natBits n) (natBits δ)) (natBits n)
    have hs1 := htwo_sz ((condBaseV (natBits n)).complexity (bitPair (natBits n) (natBits δ)))
    have hs2 := htwo_sz δ
    dsimp only [c₄]
    omega
  -- Combine all constants:
  refine ⟨c₁ + 2 * c₂ + c₃ + c₄ + 1, fun n δ y ↦ ?_⟩
  set nd := bitPair (natBits n) (natBits δ)
  have hμ_eq : μ nd y = ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) := by
    simp [μ, nd]
  have hm1 : μ nd y ≤ (2 : ℝ) ^ c₁ * condUniversalProbBits nd y := h₁ nd y
  -- Relate `condUniversalProbBits nd y` to `condUniversalProbBits (natBits n) y` via Coding:
  have hK_tri : (condUniversalPrefixBits (natBits n)).complexity y ≤
      (condUniversalPrefixBits nd).complexity y + δ + (c₃ + c₄) := by
    have ht := h₃ nd y (natBits n)
    have hk := hKnd n δ
    dsimp only [nd, c₄] at *
    omega
  have hcod_nd : condUniversalProbBits nd y ≤
      (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits nd).complexity y := (h₂ nd y).2
  have hprob_n : (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y ≤
      condUniversalProbBits (natBits n) y := (h₂ (natBits n) y).1
  have hprob_rel : condUniversalProbBits nd y ≤
      (2 : ℝ) ^ (c₂ + δ + c₃ + c₄) * condUniversalProbBits (natBits n) y := by
    have hstep : (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits nd).complexity y ≤
        (2 : ℝ) ^ (δ + c₃ + c₄) *
          (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y := by
      have hmono : (2 : ℝ)⁻¹ ^ ((condUniversalPrefixBits nd).complexity y + (δ + c₃ + c₄)) ≤
          (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      rw [pow_add] at hmono
      calc (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits nd).complexity y
          = (2 : ℝ) ^ (δ + c₃ + c₄) *
              ((2 : ℝ)⁻¹ ^ (condUniversalPrefixBits nd).complexity y *
                (2 : ℝ)⁻¹ ^ (δ + c₃ + c₄)) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (2 : ℝ) ^ (δ + c₃ + c₄) *
              (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    calc condUniversalProbBits nd y
        ≤ (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits nd).complexity y := hcod_nd
      _ ≤ (2 : ℝ) ^ c₂ * ((2 : ℝ) ^ (δ + c₃ + c₄) *
            (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits (natBits n)).complexity y) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ (2 : ℝ) ^ c₂ * ((2 : ℝ) ^ (δ + c₃ + c₄) * condUniversalProbBits (natBits n) y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprob_n (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (c₂ + δ + c₃ + c₄) * condUniversalProbBits (natBits n) y := by
          rw [← mul_assoc, ← pow_add]
          congr 2; omega
  -- Combine `hm1` and `hprob_rel`:
  have hcomb : ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) ≤
      (2 : ℝ) ^ (c₁ + c₂ + δ + c₃ + c₄) * condUniversalProbBits (natBits n) y := by
    rw [← hμ_eq]
    calc μ nd y
        ≤ (2 : ℝ) ^ c₁ * condUniversalProbBits nd y := hm1
      _ ≤ (2 : ℝ) ^ c₁ * ((2 : ℝ) ^ (c₂ + δ + c₃ + c₄) * condUniversalProbBits (natBits n) y) :=
          mul_le_mul_of_nonneg_left hprob_rel (by positivity)
      _ = (2 : ℝ) ^ (c₁ + c₂ + δ + c₃ + c₄) * condUniversalProbBits (natBits n) y := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
  have hfin_pow : (2 : ℝ)⁻¹ ^ (2 ^ n + 2 * δ + (c₁ + 2 * c₂ + c₃ + c₄ + 1)) ≤
      (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) * (2 : ℝ)⁻¹ ^ (c₁ + c₂ + δ + c₃ + c₄) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  calc ((extSetRelax n δ y).ncard : ℝ) *
        (2 : ℝ)⁻¹ ^ (2 ^ n + 2 * δ + (c₁ + 2 * c₂ + c₃ + c₄ + 1))
      ≤ ((extSetRelax n δ y).ncard : ℝ) *
          ((2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) * (2 : ℝ)⁻¹ ^ (c₁ + c₂ + δ + c₃ + c₄)) :=
        mul_le_mul_of_nonneg_left hfin_pow (by positivity)
    _ = ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + δ + 1) *
          (2 : ℝ)⁻¹ ^ (c₁ + c₂ + δ + c₃ + c₄) := by ring
    _ ≤ (2 : ℝ) ^ (c₁ + c₂ + δ + c₃ + c₄) * condUniversalProbBits (natBits n) y *
          (2 : ℝ)⁻¹ ^ (c₁ + c₂ + δ + c₃ + c₄) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = condUniversalProbBits (natBits n) y := by
        rw [mul_comm ((2 : ℝ) ^ _), mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]

/-! ### Corollaries `cor:relaxed_strict` and `cor:conditioning_shift` -/

/-- **Corollary `cor:relaxed_strict`** (`arXiv:2605.16261`, §4.1):
there exists `c : ℕ` such that whenever `K(y | n) + c ≤ 2^n`,
`|T^δ_n(y)| ≤ 2 ^ (2 * δ + c) * |T_n(y)|`. -/
theorem exists_extSetRelax_le_two_pow_mul_extSet :
    ∃ c : ℕ, ∀ (n δ : ℕ) (y : List Bool),
      (condUniversalPrefixBits (natBits n)).complexity y + c ≤ 2 ^ n →
      (extSetRelax n δ y).ncard ≤ 2 ^ (2 * δ + c) * (extSet n y).ncard := by
  obtain ⟨c₁, h₁⟩ := exists_condUniversalProbBits_le_extSet_mul
  obtain ⟨c₂, h₂⟩ := exists_extSetRelax_mul_le_condUniversalProbBits
  refine ⟨c₁ + c₂, fun n δ y hK ↦ ?_⟩
  have ha := h₂ n δ y
  have hb := h₁ n y (by omega)
  have htr : ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + 2 * δ + c₂) ≤
      (2 : ℝ) ^ c₁ * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) := ha.trans hb
  have hmul := mul_le_mul_of_nonneg_right htr
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n + 2 * δ + c₂))
  have hlhs : ((extSetRelax n δ y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n + 2 * δ + c₂) *
      (2 : ℝ) ^ (2 ^ n + 2 * δ + c₂) = ((extSetRelax n δ y).ncard : ℝ) := by
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
  have hrhs : (2 : ℝ) ^ c₁ * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) *
      (2 : ℝ) ^ (2 ^ n + 2 * δ + c₂) =
      (2 : ℝ) ^ (2 * δ + (c₁ + c₂)) * ((extSet n y).ncard : ℝ) := by
    have hsplit : (2 : ℝ) ^ (2 ^ n + 2 * δ + c₂) = (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 * δ + c₂) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have hcancel : (2 : ℝ)⁻¹ ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (by positivity)]
    calc (2 : ℝ) ^ c₁ * ((extSet n y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ n) *
            ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 * δ + c₂))
        = (2 : ℝ) ^ c₁ * (2 : ℝ) ^ (2 * δ + c₂) *
            ((2 : ℝ)⁻¹ ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n)) * ((extSet n y).ncard : ℝ) := by ring
      _ = (2 : ℝ) ^ (c₁ + (2 * δ + c₂)) * ((extSet n y).ncard : ℝ) := by
          rw [hcancel, mul_one, ← pow_add]
      _ = (2 : ℝ) ^ (2 * δ + (c₁ + c₂)) * ((extSet n y).ncard : ℝ) := by congr 2; omega
  rw [hlhs, hrhs] at hmul
  exact_mod_cast hmul

/-- **Corollary `cor:conditioning_shift`** (`arXiv:2605.16261`, §4.1):
there exists `c : ℕ` such that whenever `(condBaseV z).complexity y ≤ δ` and `K(y | n) + c ≤ 2^n`,
`|T_n(z)| ≤ 2 ^ (4 * δ + c) * |T_n(y)|`. -/
theorem exists_extSet_le_two_pow_mul_extSet_of_condBaseV :
    ∃ c : ℕ, ∀ (n δ : ℕ) (y z : List Bool),
      (condBaseV z).complexity y ≤ δ →
      (condUniversalPrefixBits (natBits n)).complexity y + c ≤ 2 ^ n →
      (extSet n z).ncard ≤ 2 ^ (4 * δ + c) * (extSet n y).ncard := by
  obtain ⟨evalV, hevalV, hV⟩ := exists_partrec_baseV
  obtain ⟨evalC, hevalC, hC⟩ := exists_partrec₂_condBaseV
  let shiftDec : List Bool →. List Bool := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun pq ↦ (evalV pq.2).bind fun zs ↦
        (evalC (bitFst zs) pq.1).map fun y ↦ bitPair y (bitSnd zs)
  have hshiftDec : Partrec shiftDec := by
    have hopt : Partrec fun r : List Bool ↦
        ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hv : Partrec fun arg : List Bool × (List Bool × List Bool) ↦ evalV arg.2.2 :=
      hevalV.comp (Computable.snd.comp Computable.snd)
    have hc : Partrec fun arg : (List Bool × (List Bool × List Bool)) × List Bool ↦
        evalC (bitFst arg.2) arg.1.2.1 :=
      hevalC.comp (primrec_bitFst.to_comp.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have hpost : Computable₂ fun (arg : (List Bool × (List Bool × List Bool)) × List Bool)
        (y : List Bool) ↦ bitPair y (bitSnd arg.2) :=
      (primrec₂_bitPair.comp Primrec.snd
        (primrec_bitSnd.comp (Primrec.snd.comp Primrec.fst))).to_comp.to₂
    exact Partrec.bind hopt (Partrec.bind hv (Partrec.map hc hpost))
  obtain ⟨c_s, hc_s⟩ := exists_complexity_baseV_le_of_partrec hshiftDec
  obtain ⟨c_r, hc_r⟩ := exists_extSetRelax_le_two_pow_mul_extSet
  have htwo_sz : ∀ m : ℕ, 2 * m.size ≤ m + 4 := two_mul_size_le_add_four'
  let c_pad := c_s + 5
  refine ⟨2 * c_pad + c_r, fun n δ y z hcyz hKy ↦ ?_⟩
  have hsub : extSet n z ⊆ extSetRelax n (2 * δ + c_pad) y := by
    intro s hs
    obtain ⟨p_zs, hp_zs, hp_zslen⟩ := exists_length_eq_ecomplexity
      (ecomplexity_baseV_ne_top (bitPair z s))
    have hzsl : p_zs.length = baseV.complexity (bitPair z s) :=
      ENat.natCast_inj.mp (hp_zslen.trans (natCast_complexity_baseV _).symm)
    obtain ⟨p_yz, hp_yz, hp_yzlen⟩ := exists_length_eq_ecomplexity
      (ecomplexity_condBaseV_ne_top z y)
    have hyzl : p_yz.length = (condBaseV z).complexity y :=
      ENat.natCast_inj.mp (hp_yzlen.trans (natCast_complexity_condBaseV _ _).symm)
    have hmem : bitPair y s ∈ shiftDec (selfDelimitingCode p_yz ++ p_zs) := by
      simp only [shiftDec, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
      refine ⟨(p_yz, p_zs), decodeSelfDelimiting?_selfDelimitingCode_append p_yz p_zs, ?_⟩
      refine ⟨bitPair z s, (hV p_zs _).mp hp_zs, ?_⟩
      refine ⟨y, by simpa using (hC z p_yz y).mp hp_yz, by simp⟩
    have hcy := hc_s (selfDelimitingCode p_yz ++ p_zs) (bitPair y s) hmem
    rw [List.length_append, length_selfDelimitingCode] at hcy
    have hsz := htwo_sz p_yz.length
    change baseV.complexity (bitPair y s) ≤ 2 ^ n + (2 * δ + c_pad)
    dsimp only [c_pad]
    have hs' : baseV.complexity (bitPair z s) ≤ 2 ^ n := hs
    omega
  have h1 : (extSet n z).ncard ≤ (extSetRelax n (2 * δ + c_pad) y).ncard :=
    Set.ncard_le_ncard hsub (finite_and_ncard_extSetRelax_lt n (2 * δ + c_pad) y).1
  have h2 := hc_r n (2 * δ + c_pad) y (by omega)
  have hexp : 2 * (2 * δ + c_pad) + c_r = 4 * δ + (2 * c_pad + c_r) := by omega
  rw [hexp] at h2
  exact h1.trans h2

end Papers.arxiv_2605_16261
