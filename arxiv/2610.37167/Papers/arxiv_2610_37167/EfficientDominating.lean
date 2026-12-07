module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Ping Deng, Xuanlong Ma, "Notes on
   efficient dominating sets and efficient open dominating sets in circulant graphs",
   arXiv:2610.37167 (v2), https://arxiv.org/abs/2610.37167. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37167.Preliminaries

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Efficient Dominating Sets in Circulant Graphs

Formalization of Section 3 (`Efficient dominating sets`) of Yun-Ping Deng and Xuanlong Ma,
*Notes on efficient dominating sets and efficient open dominating sets in circulant graphs*
(`arXiv:2610.37167v2`,
`V3-Efficient-dominating-sets-cayley-graph.tex`), together with
non-vacuity witnesses on concrete circulant graphs.

## Main declarations

- **Characterization of efficient dominating sets (`\label{dl-3.1}`)**:
  `exists_circulantGraph_isEfficientDominatingSet_iff` (and
  `exists_nonempty_circulantGraph_isEfficientDominatingSet_iff` when `D ⊂ Set.univ`).
- **Existence criterion for circulant graphs (`\label{dl-3.2}`)**:
  `exists_isEfficientDominatingSet_circulantGraph_iff`.
- **Subgroup and coset corollary (`\label{co-3.3}`)**:
  `exists_isEfficientDominatingSet_circulantGraph_iff_exists_addSubgroup`,
  `coset_isEfficientDominatingSet_of_exists_circulantGraph`.
- **Structure of all efficient dominating sets (`\label{dl-3.4}`)**:
  `structure_of_isEfficientDominatingSet_circulantGraph`.
- **Periodic quotient reduction (`\label{dl-3.5}`)**:
  `exists_isEfficientDominatingSet_circulantGraph_periodic_iff`.
- **Non-vacuity witnesses**:
  `witness_dl_3_4_zmod_6`, `witness_dl_3_5_zmod_12`.

## Source correspondence

- Section 3, Theorem 3.1 (`\label{dl-3.1}`, lines 334–339):
  `exists_circulantGraph_isEfficientDominatingSet_iff`,
  `exists_nonempty_circulantGraph_isEfficientDominatingSet_iff`.
- Section 3, Theorem 3.2 (`\label{dl-3.2}`, lines 369–374):
  `exists_isEfficientDominatingSet_circulantGraph_iff`.
- Section 3, Corollary 3.3 (`\label{co-3.3}`, lines 400–404):
  `exists_isEfficientDominatingSet_circulantGraph_iff_exists_addSubgroup`,
  `coset_isEfficientDominatingSet_of_exists_circulantGraph`.
- Section 3, Theorem 3.4 (`\label{dl-3.4}`, lines 409–423):
  `structure_of_isEfficientDominatingSet_circulantGraph`.
- Section 3, Theorem 3.5 (`\label{dl-3.5}`, lines 463–474):
  `exists_isEfficientDominatingSet_circulantGraph_periodic_iff`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2610_37167

/-! ### 1. Characterization of Efficient Dominating Sets -/

section Theorem31

/-- If `D : Set (ZMod n)` (`n ≠ 0`) has `D.ncard ∣ n`, `Nat.Coprime D.ncard (n / D.ncard)`, and
no two distinct elements `d, d' ∈ D` satisfy `(d - d').val ≡ 0 [MOD D.ncard]`, then `D` is an
efficient dominating set of `SimpleGraph.circulantGraph S` where
`S = (AddSubgroup.zmultiples (D.ncard : ZMod n) : Set (ZMod n)) \ {0}`. -/
private lemma isEfficientDominatingSet_zmultiples_sdiff_zero {n : ℕ} [NeZero n]
    {D : Set (ZMod n)} (hdvd : D.ncard ∣ n)
    (hmod : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ¬ (d - d').val ≡ 0 [MOD D.ncard]) :
    let S : Set (ZMod n) :=
      (AddSubgroup.zmultiples (D.ncard : ZMod n) : Set (ZMod n)) \ {0}
    (0 : ZMod n) ∉ S ∧ -S = S ∧ (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D := by
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (D.ncard : ZMod n)
  let S : Set (ZMod n) := (H : Set (ZMod n)) \ {0}
  have h0S : (0 : ZMod n) ∉ S := fun h ↦ h.2 rfl
  have hsymS : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
      AddSubgroup.neg_mem_iff, neg_eq_zero]
  have hS0 : insert (0 : ZMod n) S = (H : Set (ZMod n)) := by
    ext x
    simp only [S, Set.mem_insert_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | hx); exacts [H.zero_mem, hx.1],
      fun hx ↦ (eq_or_ne x 0).imp id fun hne ↦ ⟨hx, hne⟩⟩
  have hcompHD : AddSubgroup.IsComplement (H : Set (ZMod n)) D :=
    (isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd hmod).symm_set
  have hEDS : (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D := by
    rw [SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsymS, hS0]
    exact hcompHD
  exact ⟨h0S, hsymS, hEDS⟩

/-- Let `D` be a subset of `ZMod n` (`n ≠ 0`) such that `D.ncard` divides `n` and is coprime to
`n / D.ncard`. Then `D` is an efficient dominating set of some circulant graph
`SimpleGraph.circulantGraph S` (with `0 ∉ S` and `-S = S`) if and only if
`¬ (d - d').val ≡ 0 [MOD D.ncard]` for all distinct `d, d' ∈ D`.

This holds without assuming `D` is a proper subset of `ZMod n` (when `D ⊂ Set.univ`, `S` can be
chosen nonempty; see `exists_nonempty_circulantGraph_isEfficientDominatingSet_iff`). -/
theorem exists_circulantGraph_isEfficientDominatingSet_iff {n : ℕ} [NeZero n]
    {D : Set (ZMod n)} (hdvd : D.ncard ∣ n) (hcop : Nat.Coprime D.ncard (n / D.ncard)) :
    (∃ S : Set (ZMod n), (0 : ZMod n) ∉ S ∧ -S = S ∧
      (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) ↔
      ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ¬ (d - d').val ≡ 0 [MOD D.ncard] := by
  refine ⟨?_, fun hmod ↦ ?_⟩
  · rintro ⟨S, h0, hsym, hD⟩ d hd d' hd' hne
    have hcomp : AddSubgroup.IsComplement D (insert (0 : ZMod n) S) :=
      ((SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mp hD).symm_set
    have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hcomp).2
    rw [Nat.card_zmod] at hmul
    have hD_pos : 0 < D.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
    have hk : (insert (0 : ZMod n) S).ncard = n / D.ncard := by
      have hdiv := congrArg (· / D.ncard) hmul
      simpa [Nat.mul_div_right _ hD_pos] using hdiv.symm
    have hcop' : Nat.Coprime D.ncard (insert (0 : ZMod n) S).ncard := hk ▸ hcop
    exact not_sub_val_modEq_zero_of_isComplement_coprime hcomp hcop' hd hd' hne
  · exact ⟨_, isEfficientDominatingSet_zmultiples_sdiff_zero hdvd hmod⟩

/-- Proper-subset variant explicitly retaining `D ⊂ Set.univ` and establishing existence of a
**nonempty** inverse-closed loop-free connection set `S`. -/
theorem exists_nonempty_circulantGraph_isEfficientDominatingSet_iff {n : ℕ} [NeZero n]
    {D : Set (ZMod n)} (hproper : D ⊂ Set.univ) (hdvd : D.ncard ∣ n)
    (hcop : Nat.Coprime D.ncard (n / D.ncard)) :
    (∃ S : Set (ZMod n), S.Nonempty ∧ (0 : ZMod n) ∉ S ∧ -S = S ∧
      (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) ↔
      ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ¬ (d - d').val ≡ 0 [MOD D.ncard] := by
  refine ⟨fun ⟨S, _, h0, hsym, hD⟩ ↦
    (exists_circulantGraph_isEfficientDominatingSet_iff hdvd hcop).mp ⟨S, h0, hsym, hD⟩,
    fun hmod ↦ ?_⟩
  obtain ⟨h0S, hsymS, hEDS⟩ := isEfficientDominatingSet_zmultiples_sdiff_zero hdvd hmod
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (D.ncard : ZMod n)
  let S : Set (ZMod n) := (H : Set (ZMod n)) \ {0}
  have hlt_card : D.ncard < n := by
    have hlt := Set.ncard_lt_ncard hproper (Set.finite_univ (α := ZMod n))
    simpa [Nat.card_zmod] using hlt
  have hD_pos : 0 < D.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have hq_gt : 1 < n / D.ncard := by
    rw [Nat.lt_div_iff_mul_lt' hdvd, mul_one]
    exact hlt_card
  have hH_card : (H : Set (ZMod n)).ncard = n / D.ncard := ncard_zmultiples_zmod hdvd
  have hS_ne : S.Nonempty := by
    have hS_card : S.ncard = n / D.ncard - 1 := by
      have h0H : (0 : ZMod n) ∈ (H : Set (ZMod n)) := H.zero_mem
      rw [show S = (H : Set (ZMod n)) \ {0} from rfl,
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0H) (Set.toFinite _), Set.ncard_singleton,
        hH_card]
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  exact ⟨S, hS_ne, h0S, hsymS, hEDS⟩

end Theorem31

/-! ### 2. Existence Criterion and Subgroup Corollary -/

section Theorem32AndCorollary33

/-- Let `S` be an inverse-closed subset of `ZMod n \ {0}` (`n ≠ 0`) such that `S.ncard + 1`
divides `n` and is coprime to `n / (S.ncard + 1)`. Then `SimpleGraph.circulantGraph S` admits an
efficient dominating set if and only if `¬ (s - s').val ≡ 0 [MOD (insert (0 : ZMod n) S).ncard]`
for all distinct `s, s' ∈ insert (0 : ZMod n) S`. -/
theorem exists_isEfficientDominatingSet_circulantGraph_iff {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hdvd : (S.ncard + 1) ∣ n) (hcop : Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1))) :
    (∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) ↔
      ∀ s ∈ insert (0 : ZMod n) S, ∀ s' ∈ insert (0 : ZMod n) S,
        s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (insert (0 : ZMod n) S).ncard] := by
  have hS0_card : (insert (0 : ZMod n) S).ncard = S.ncard + 1 :=
    Set.ncard_insert_of_notMem h0 S.toFinite
  refine ⟨fun ⟨D, hD⟩ s hs s' hs' hne ↦ ?_, fun hmod ↦ ?_⟩
  · have hcomp : AddSubgroup.IsComplement (insert (0 : ZMod n) S) D :=
      (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mp hD
    have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hcomp).2
    rw [Nat.card_zmod, hS0_card] at hmul
    have hD_card : D.ncard = n / (S.ncard + 1) := by
      have hdiv := congrArg (· / (S.ncard + 1)) hmul
      simpa [Nat.mul_div_right _ (Nat.succ_pos S.ncard)] using hdiv.symm
    have hcop' : Nat.Coprime (insert (0 : ZMod n) S).ncard D.ncard := by
      rw [hS0_card, hD_card]
      exact hcop
    exact not_sub_val_modEq_zero_of_isComplement_coprime hcomp hcop' hs hs' hne
  · have hcomp : AddSubgroup.IsComplement (insert (0 : ZMod n) S)
        (AddSubgroup.zmultiples ((S.ncard + 1 : ℕ) : ZMod n) : Set (ZMod n)) := by
      rw [← hS0_card]
      exact isComplement_zmultiples_of_not_sub_val_modEq_zero (by rwa [hS0_card]) hmod
    exact ⟨_, (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mpr hcomp⟩

/-- Under `0 ∉ S`, `-S = S`, `(S.ncard + 1) ∣ n`, and
`Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1))`, `SimpleGraph.circulantGraph S` admits an efficient
dominating set if and only if it admits an efficient dominating set that is an additive subgroup of
`ZMod n`. -/
theorem exists_isEfficientDominatingSet_circulantGraph_iff_exists_addSubgroup
    {n : ℕ} [NeZero n] {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hdvd : (S.ncard + 1) ∣ n) (hcop : Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1))) :
    (∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) ↔
      ∃ H : AddSubgroup (ZMod n),
        (SimpleGraph.circulantGraph S).IsEfficientDominatingSet (H : Set (ZMod n)) := by
  refine ⟨fun hex ↦ ?_, fun ⟨H, hH⟩ ↦ ⟨H, hH⟩⟩
  have hmod := (exists_isEfficientDominatingSet_circulantGraph_iff h0 hsym hdvd hcop).mp hex
  have hS0_card : (insert (0 : ZMod n) S).ncard = S.ncard + 1 :=
    Set.ncard_insert_of_notMem h0 S.toFinite
  refine ⟨AddSubgroup.zmultiples ((S.ncard + 1 : ℕ) : ZMod n), ?_⟩
  rw [SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym]
  rw [← hS0_card]
  exact isComplement_zmultiples_of_not_sub_val_modEq_zero (by rwa [hS0_card]) hmod

/-- Under `0 ∉ S`, `-S = S`, `(S.ncard + 1) ∣ n`, and
`Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1))`, if `SimpleGraph.circulantGraph S` admits an
efficient dominating set, then every coset `{x} + H` of any (equivalently, the unique) additive
subgroup `H` of `ZMod n` of cardinality `n / (S.ncard + 1)` is an efficient dominating set. -/
theorem coset_isEfficientDominatingSet_of_exists_circulantGraph
    {n : ℕ} [NeZero n] {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hdvd : (S.ncard + 1) ∣ n) (hcop : Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1)))
    (hex : ∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D)
    {H : AddSubgroup (ZMod n)} (hH : (H : Set (ZMod n)).ncard = n / (S.ncard + 1))
    (x : ZMod n) :
    (SimpleGraph.circulantGraph S).IsEfficientDominatingSet
      (({x} : Set (ZMod n)) + (H : Set (ZMod n))) := by
  have hmod := (exists_isEfficientDominatingSet_circulantGraph_iff h0 hsym hdvd hcop).mp hex
  have hS0_card : (insert (0 : ZMod n) S).ncard = S.ncard + 1 :=
    Set.ncard_insert_of_notMem h0 S.toFinite
  have hn_eq : n = (S.ncard + 1) * (n / (S.ncard + 1)) := (Nat.mul_div_cancel' hdvd).symm
  have hH_eq : H = AddSubgroup.zmultiples ((S.ncard + 1 : ℕ) : ZMod n) :=
    eq_zmultiples_of_ncard_addSubgroup_zmod hn_eq hH
  have hcomp : AddSubgroup.IsComplement (insert (0 : ZMod n) S) (H : Set (ZMod n)) := by
    rw [hH_eq, ← hS0_card]
    exact isComplement_zmultiples_of_not_sub_val_modEq_zero (by rwa [hS0_card]) hmod
  rw [SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym, add_comm]
  exact hcomp.add_singleton_right x

end Theorem32AndCorollary33

/-! ### 3. Structure of All Efficient Dominating Sets -/

section Theorem34

/-- Let `S` be an inverse-closed subset of `ZMod n \ {0}` (`n ≠ 0`) with `S.ncard + 1 ∣ n` and
`Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1))`, and suppose `SimpleGraph.circulantGraph S` admits
an efficient dominating set. Letting `𝔻` be the collection of all efficient dominating sets of
`SimpleGraph.circulantGraph S` and `S₀ = insert 0 S`:
1. `{ {i} + S₀.ncard • ℤ_n | i < S₀.ncard } ⊆ 𝔻` and every `D ∈ 𝔻` has the form
   `{ i + k_i * (n / S₀.ncard) | i < n / S₀.ncard }` for some function `k : ℕ → ℕ` satisfying
   `∀ i < n / S₀.ncard, k i < S₀.ncard`;
2. For any `D ∈ 𝔻`, `l : ZMod n`, and `k : ℤ` coprime to `D.ncard`, the affine image
   `(k • ·) '' D + {l}` belongs to `𝔻`. -/
theorem structure_of_isEfficientDominatingSet_circulantGraph {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hdvd : (S.ncard + 1) ∣ n) (hcop : Nat.Coprime (S.ncard + 1) (n / (S.ncard + 1)))
    (hex : ∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) :
    let S₀ : Set (ZMod n) := insert 0 S
    let 𝔻 : Set (Set (ZMod n)) :=
      {D : Set (ZMod n) | (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D}
    ((fun i : ℕ ↦ ({(i : ZMod n)} : Set (ZMod n)) +
        (AddSubgroup.zmultiples (S₀.ncard : ZMod n) : Set (ZMod n))) '' Set.Iio S₀.ncard ⊆ 𝔻) ∧
      (𝔻 ⊆ {D : Set (ZMod n) | ∃ k : ℕ → ℕ, (∀ i < n / S₀.ncard, k i < S₀.ncard) ∧
        D = (fun i : ℕ ↦
          (i : ZMod n) + (k i : ZMod n) * ((n / S₀.ncard : ℕ) : ZMod n)) ''
            Set.Iio (n / S₀.ncard)}) ∧
      (∀ D ∈ 𝔻, ∀ (l : ZMod n) (k : ℤ), IsCoprime k (D.ncard : ℤ) →
        ((k • ·) '' D + ({l} : Set (ZMod n))) ∈ 𝔻) := by
  intro S₀ 𝔻
  have hS0_card : S₀.ncard = S.ncard + 1 := Set.ncard_insert_of_notMem h0 S.toFinite
  have hdvd₀ : S₀.ncard ∣ n := hS0_card ▸ hdvd
  have hcop₀ : Nat.Coprime S₀.ncard (n / S₀.ncard) := hS0_card ▸ hcop
  have hmodS : ∀ s ∈ S₀, ∀ s' ∈ S₀, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD S₀.ncard] :=
    (exists_isEfficientDominatingSet_circulantGraph_iff h0 hsym hdvd hcop).mp hex
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    have hcomp : AddSubgroup.IsComplement S₀
        (AddSubgroup.zmultiples (S₀.ncard : ZMod n) : Set (ZMod n)) :=
      isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd₀ hmodS
    have hcomp_coset : AddSubgroup.IsComplement S₀
        (({(i : ZMod n)} : Set (ZMod n)) +
          (AddSubgroup.zmultiples (S₀.ncard : ZMod n) : Set (ZMod n))) := by
      rw [add_comm]
      exact hcomp.add_singleton_right (i : ZMod n)
    exact (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mpr
      hcomp_coset
  · intro D hD
    have hD_card : D.ncard = n / S₀.ncard := by
      have hn := card_eq_of_isEfficientDominatingSet_circulantGraph h0 hsym hD
      have hS0_pos : 0 < S₀.ncard := by rw [hS0_card]; exact Nat.succ_pos S.ncard
      rw [← hS0_card] at hn
      have hdiv := congrArg (· / S₀.ncard) hn
      simpa [Nat.mul_div_right _ hS0_pos] using hdiv.symm
    have hDdvd : D.ncard ∣ n := hD_card ▸ Nat.div_dvd_of_dvd hdvd₀
    have hD_pos : 0 < D.ncard := Nat.pos_of_dvd_of_pos hDdvd (Nat.pos_of_ne_zero (NeZero.ne n))
    have hDcop : Nat.Coprime D.ncard (n / D.ncard) := by
      rw [hD_card, Nat.div_div_self hdvd₀ (NeZero.ne n)]
      exact hcop₀.symm
    have hmodD : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ¬ (d - d').val ≡ 0 [MOD D.ncard] :=
      (exists_circulantGraph_isEfficientDominatingSet_iff hDdvd hDcop).mp ⟨S, h0, hsym, hD⟩
    have hmod_val : ∀ d ∈ D, ∀ d' ∈ D, d.val % D.ncard = d'.val % D.ncard → d = d' := by
      intro d hd d' hd' hrem
      by_contra hne
      exact hmodD d hd d' hd' hne ((sub_val_modEq_zero_iff_val_modEq hDdvd).mpr hrem)
    let f : D → Fin D.ncard := fun d ↦ ⟨d.1.val % D.ncard, Nat.mod_lt _ hD_pos⟩
    have hf_inj : Function.Injective f := fun d d' hff ↦
      Subtype.ext (hmod_val d.1 d.2 d'.1 d'.2 (congrArg Fin.val hff))
    have hf_surj : Function.Surjective f := by
      classical
      have : Fintype D := D.toFinite.fintype
      have hcard_eq : Fintype.card D = Fintype.card (Fin D.ncard) := by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
    choose g hg using hf_surj
    let k : ℕ → ℕ :=
      fun i ↦ if hi : i < n / S₀.ncard then (g ⟨i, hD_card ▸ hi⟩).1.val / D.ncard else 0
    have hk_eq : ∀ i (hi : i < n / S₀.ncard), k i = (g ⟨i, hD_card ▸ hi⟩).1.val / D.ncard :=
      fun i hi ↦ by dsimp only [k]; split_ifs; rfl
    refine ⟨k, fun i hi ↦ ?_, Set.Subset.antisymm (fun d hd ↦ ?_) ?_⟩
    · rw [hk_eq i hi]
      have hlt_n : (g ⟨i, hD_card ▸ hi⟩).1.val < n := ZMod.val_lt _
      have hlt_mul : (g ⟨i, hD_card ▸ hi⟩).1.val < S₀.ncard * D.ncard := by
        calc (g ⟨i, hD_card ▸ hi⟩).1.val < n := hlt_n
          _ = S₀.ncard * D.ncard := by rw [hD_card, Nat.mul_div_cancel' hdvd₀]
      exact (Nat.div_lt_iff_lt_mul hD_pos).mpr hlt_mul
    · refine ⟨d.val % D.ncard, hD_card ▸ Nat.mod_lt _ hD_pos, ?_⟩
      have hlt_q : d.val % D.ncard < n / S₀.ncard := hD_card ▸ Nat.mod_lt _ hD_pos
      dsimp only
      rw [hk_eq _ hlt_q]
      have hg_eq : (g ⟨d.val % D.ncard, hD_card ▸ hlt_q⟩).1 = d :=
        hmod_val _ (g ⟨d.val % D.ncard, hD_card ▸ hlt_q⟩).2 d hd
          (congrArg Fin.val (hg ⟨d.val % D.ncard, hD_card ▸ hlt_q⟩))
      rw [hg_eq]
      have hdiv_mod : d.val % D.ncard + d.val / D.ncard * D.ncard = d.val := by
        rw [mul_comm, Nat.mod_add_div]
      calc ((d.val % D.ncard : ℕ) : ZMod n) +
            ((d.val / D.ncard : ℕ) : ZMod n) * ((n / S₀.ncard : ℕ) : ZMod n)
          = ((d.val % D.ncard + d.val / D.ncard * D.ncard : ℕ) : ZMod n) := by
              rw [hD_card]
              push_cast
              ring
        _ = (d.val : ZMod n) := by rw [hdiv_mod]
        _ = d := ZMod.natCast_zmod_val d
    · rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_Iio] at hi
      dsimp only
      rw [hk_eq i hi]
      let x := g ⟨i, hD_card ▸ hi⟩
      have hx_rem : x.1.val % D.ncard = i := congrArg Fin.val (hg ⟨i, hD_card ▸ hi⟩)
      have hx_eq : ((i : ZMod n) + ((x.1.val / D.ncard : ℕ) : ZMod n) *
          ((n / S₀.ncard : ℕ) : ZMod n)) = x.1 := by
        have hdiv_mod : i + x.1.val / D.ncard * D.ncard = x.1.val := by
          rw [← hx_rem, mul_comm, Nat.mod_add_div]
        calc ((i : ZMod n) + ((x.1.val / D.ncard : ℕ) : ZMod n) * ((n / S₀.ncard : ℕ) : ZMod n))
            = ((i + x.1.val / D.ncard * D.ncard : ℕ) : ZMod n) := by
                rw [hD_card]
                push_cast
                ring
          _ = (x.1.val : ZMod n) := by rw [hdiv_mod]
          _ = x.1 := ZMod.natCast_zmod_val x.1
      rw [hx_eq]
      exact x.2
  · intro D hD l k hk
    have hcomp : AddSubgroup.IsComplement S₀ D :=
      (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mp hD
    have hcomp_mul : AddSubgroup.IsComplement S₀ ((k • ·) '' D) :=
      (isComplement_zsmul_of_isCoprime_ncard hcomp.symm_set hk).symm_set
    have hcomp_add : AddSubgroup.IsComplement S₀ ((k • ·) '' D + ({l} : Set (ZMod n))) :=
      hcomp_mul.add_singleton_right l
    exact (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mpr hcomp_add

end Theorem34

/-! ### 4. Periodic Quotient Reduction -/

section Theorem35

/-- Canonical group isomorphism `(ZMod n ⧸ AddSubgroup.zmultiples (q : ZMod n)) ≃+ ZMod q` when
`q ∣ n` (`n ≠ 0`). -/
private noncomputable def zmodQuotientZMultiplesEquiv {n q : ℕ} [NeZero n] (hq : q ∣ n) :
    (ZMod n ⧸ AddSubgroup.zmultiples (q : ZMod n)) ≃+ ZMod q := by
  let π : ZMod n →+ ZMod q := (ZMod.castHom hq (ZMod q)).toAddMonoidHom
  have hker : π.ker = AddSubgroup.zmultiples (q : ZMod n) := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change ZMod.castHom hq (ZMod q) x = 0 ↔ x ∈ AddSubgroup.zmultiples (q : ZMod n)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod q) q x.val,
      ← Nat.modEq_zero_iff_dvd, ← sub_zero x, sub_val_modEq_zero_iff_mem_zmultiples hq, sub_zero]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective π (ZMod.castHom_surjective hq))

private lemma isComplement_map_addEquiv {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) {M N : Set G} (h : AddSubgroup.IsComplement M N) :
    AddSubgroup.IsComplement (e '' M) (e '' N) := by
  let eM : M ≃ (e '' M : Set H) :=
    { toFun := fun m ↦ ⟨e m.1, m.1, m.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rcases y.2 with ⟨m, hm, hm_eq⟩; rw [← hm_eq, e.symm_apply_apply]; exact hm⟩
      left_inv := fun m ↦ Subtype.ext (e.symm_apply_apply m.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  let eN : N ≃ (e '' N : Set H) :=
    { toFun := fun n ↦ ⟨e n.1, n.1, n.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rcases y.2 with ⟨n, hn, hn_eq⟩; rw [← hn_eq, e.symm_apply_apply]; exact hn⟩
      left_inv := fun n ↦ Subtype.ext (e.symm_apply_apply n.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have heq : (fun x : (e '' M : Set H) × (e '' N : Set H) ↦ (x.1 : H) + (x.2 : H)) ∘
      (Equiv.prodCongr eM eN) =
      e ∘ (fun x : M × N ↦ (x.1 : G) + (x.2 : G)) :=
    funext fun x ↦ (map_add e (x.1 : G) (x.2 : G)).symm
  rw [AddSubgroup.IsComplement, ← (Equiv.prodCongr eM eN).bijective_comp, heq]
  exact e.bijective.comp h

private lemma isComplement_map_addEquiv_iff {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) {M N : Set G} :
    AddSubgroup.IsComplement (e '' M) (e '' N) ↔ AddSubgroup.IsComplement M N := by
  refine ⟨fun h ↦ ?_, fun h ↦ isComplement_map_addEquiv e h⟩
  have heM : M = e.symm '' (e '' M) := by ext x; simp [Set.mem_image]
  have heN : N = e.symm '' (e '' N) := by ext x; simp [Set.mem_image]
  rw [heM, heN]
  exact isComplement_map_addEquiv e.symm h

private lemma castHom_injOn_val_lt {n q : ℕ} [NeZero n] (hq : q ∣ n)
    {T : Set (ZMod n)} (hT : ∀ t ∈ T, t.val < q) :
    Set.InjOn (ZMod.castHom hq (ZMod q)) T := by
  intro t ht t' ht' htt'
  have hval_eq : (t.val : ZMod q) = (t'.val : ZMod q) := by
    calc (t.val : ZMod q)
        = ZMod.castHom hq (ZMod q) (t.val : ZMod n) := (map_natCast _ t.val).symm
      _ = ZMod.castHom hq (ZMod q) t := by rw [ZMod.natCast_zmod_val]
      _ = ZMod.castHom hq (ZMod q) t' := htt'
      _ = ZMod.castHom hq (ZMod q) (t'.val : ZMod n) := by rw [ZMod.natCast_zmod_val]
      _ = (t'.val : ZMod q) := map_natCast _ t'.val
  have hval : t.val = t'.val := by
    rw [← ZMod.val_natCast_of_lt (hT t ht), ← ZMod.val_natCast_of_lt (hT t' ht'), hval_eq]
  rw [← ZMod.natCast_zmod_val t, ← ZMod.natCast_zmod_val t', hval]

private lemma ncard_castHom_image_of_stabilizer {n q m : ℕ} [NeZero n]
    (hq_dvd_n : q ∣ n) (hm_pos : 0 < m) {S₀ : Set (ZMod n)}
    (hA_eq : AddAction.stabilizer (ZMod n) S₀ = AddSubgroup.zmultiples (q : ZMod n))
    (hA_card : (AddAction.stabilizer (ZMod n) S₀ : Set (ZMod n)).ncard = m) :
    ((ZMod.castHom hq_dvd_n (ZMod q)) '' S₀).ncard = S₀.ncard / m := by
  classical
  let πHom : ZMod n →+* ZMod q := ZMod.castHom hq_dvd_n (ZMod q)
  let A : AddSubgroup (ZMod n) := AddAction.stabilizer (ZMod n) S₀
  let Tq : Set (ZMod q) := πHom '' S₀
  have hfib : ∀ y ∈ Tq, (S₀ ∩ πHom ⁻¹' {y}).ncard = m := by
    rintro y ⟨x, hx, rfl⟩
    have hset : S₀ ∩ πHom ⁻¹' {πHom x} = (x + ·) '' (A : Set (ZMod n)) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image,
        SetLike.mem_coe]
      have hker_iff : z - x ∈ A ↔ πHom z = πHom x := by
        rw [show A = AddSubgroup.zmultiples (q : ZMod n) from hA_eq,
          ← sub_val_modEq_zero_iff_mem_zmultiples hq_dvd_n, Nat.modEq_zero_iff_dvd,
          ← CharP.cast_eq_zero_iff (ZMod q) q (z - x).val, ← ZMod.cast_eq_val,
          ← ZMod.castHom_apply (z - x)]
        change πHom (z - x) = 0 ↔ πHom z = πHom x
        rw [map_sub, sub_eq_zero]
      refine ⟨fun ⟨_, hzπ⟩ ↦ ⟨z - x, hker_iff.mpr hzπ, add_sub_cancel x z⟩,
        fun ⟨a, ha, hax⟩ ↦ ?_⟩
      have ha_stab : a +ᵥ S₀ = S₀ := AddAction.mem_stabilizer_iff.mp ha
      have hmemS0 : z ∈ S₀ := by
        rw [← hax, add_comm x a]
        exact ha_stab ▸ ⟨x, hx, rfl⟩
      exact ⟨hmemS0, hker_iff.mp (by simpa [← hax] using ha)⟩
    rw [hset, Set.ncard_image_of_injective (A : Set (ZMod n)) (fun a b hab ↦ add_left_cancel hab),
      hA_card]
  let S₀F : Finset (ZMod n) := S₀.toFinite.toFinset
  let TqF : Finset (ZMod q) := Tq.toFinite.toFinset
  have hS₀F_coe : (S₀F : Set (ZMod n)) = S₀ := S₀.toFinite.coe_toFinset
  have hTqF_coe : (TqF : Set (ZMod q)) = Tq := Tq.toFinite.coe_toFinset
  have hmaps : ∀ x ∈ S₀F, πHom x ∈ TqF := fun x hx ↦ by
    rw [← Finset.mem_coe, hTqF_coe]
    exact ⟨x, by rwa [← hS₀F_coe], rfl⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (f := ⇑πHom) hmaps
  have hsum : ∑ y ∈ TqF, (S₀F.filter fun x ↦ πHom x = y).card = ∑ _ ∈ TqF, m := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hfilt : ((S₀F.filter fun x ↦ πHom x = y : Finset (ZMod n)) : Set (ZMod n)) =
        S₀ ∩ πHom ⁻¹' {y} := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      rw [← Finset.mem_coe, hS₀F_coe]
    rw [← Set.ncard_coe_finset, hfilt]
    exact hfib y (hTqF_coe ▸ hy)
  have hmul : S₀.ncard = Tq.ncard * m := by
    rw [← hS₀F_coe, Set.ncard_coe_finset, hpart, hsum, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_coe_finset, hTqF_coe]
  have hdiv := congrArg (· / m) hmul
  simpa [Nat.mul_div_left _ hm_pos] using hdiv.symm

private lemma lift_isComplement_castHom {n q : ℕ} [NeZero n] [NeZero q] (hq_dvd_n : q ∣ n)
    {S₀ : Set (ZMod n)}
    (hA_eq : AddAction.stabilizer (ZMod n) S₀ = AddSubgroup.zmultiples (q : ZMod n))
    (e : (ZMod n ⧸ AddAction.stabilizer (ZMod n) S₀) ≃+ ZMod q)
    (he_mk : ∀ x : ZMod n, e (QuotientAddGroup.mk x) = ZMod.castHom hq_dvd_n (ZMod q) x)
    {Dq : Set (ZMod q)}
    (hDq_comp : AddSubgroup.IsComplement ((ZMod.castHom hq_dvd_n (ZMod q)) '' S₀) Dq) :
    ∃ D : Set (ZMod n), AddSubgroup.IsComplement S₀ D := by
  let A : AddSubgroup (ZMod n) := AddAction.stabilizer (ZMod n) S₀
  let πHom : ZMod n →+* ZMod q := ZMod.castHom hq_dvd_n (ZMod q)
  let Dq_lifts : Set (ZMod n) := {d : ZMod n | πHom d ∈ Dq ∧ d.val < q}
  have hπ_Dq : πHom '' Dq_lifts = Dq := by
    ext y
    refine ⟨fun ⟨d, hd, hdy⟩ ↦ hdy ▸ hd.1, fun hy ↦ ?_⟩
    have hy_eq : πHom (y.val : ZMod n) = y := by rw [map_natCast, ZMod.natCast_zmod_val]
    have hq_le_n : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hq_dvd_n
    have hval_lt_n : ((y.val : ZMod n)).val < q := by
      rw [ZMod.val_natCast_of_lt ((ZMod.val_lt y).trans_le hq_le_n)]
      exact ZMod.val_lt y
    exact ⟨(y.val : ZMod n), ⟨by rwa [hy_eq], hval_lt_n⟩, hy_eq⟩
  have hDq_lifts_inj : Set.InjOn πHom Dq_lifts :=
    castHom_injOn_val_lt hq_dvd_n fun _ hd ↦ hd.2
  have hAD : (A : Set (ZMod n)) ∩ (Dq_lifts - Dq_lifts) = {0} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hxA, d₁, hd₁, d₂, hd₂, rfl⟩
      have hmemA : d₁ - d₂ ∈ A := hxA
      have hπ0 : πHom (d₁ - d₂) = 0 := by
        rw [show A = AddSubgroup.zmultiples (q : ZMod n) from hA_eq,
          ← sub_val_modEq_zero_iff_mem_zmultiples hq_dvd_n, Nat.modEq_zero_iff_dvd,
          ← CharP.cast_eq_zero_iff (ZMod q) q (d₁ - d₂).val, ← ZMod.cast_eq_val,
          ← ZMod.castHom_apply (d₁ - d₂)] at hmemA
        exact hmemA
      have hd_eq : d₁ = d₂ := hDq_lifts_inj hd₁ hd₂ (sub_eq_zero.mp (map_sub πHom d₁ d₂ ▸ hπ0))
      simp [hd_eq]
    · obtain ⟨y₀, hy₀⟩ := hDq_comp.nonempty_right
      have hne : Dq_lifts.Nonempty := by
        rw [← Set.image_nonempty (f := πHom), hπ_Dq]
        exact ⟨y₀, hy₀⟩
      obtain ⟨d₀, hd₀⟩ := hne
      exact Set.singleton_subset_iff.mpr ⟨A.zero_mem, d₀, hd₀, d₀, hd₀, sub_self d₀⟩
  have hq_comp : AddSubgroup.IsComplement
      ((QuotientAddGroup.mk : ZMod n → ZMod n ⧸ A) '' S₀)
      ((QuotientAddGroup.mk : ZMod n → ZMod n ⧸ A) '' (Dq_lifts + (A : Set (ZMod n)))) := by
    rw [QuotientAddGroup.image_mk_add_coe, ← isComplement_map_addEquiv_iff e]
    have hs_img : e '' ((QuotientAddGroup.mk : ZMod n → ZMod n ⧸ A) '' S₀) = πHom '' S₀ := by
      ext y
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, (he_mk x).symm.trans hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (he_mk x).trans hxy⟩⟩
    have hd_img : e '' ((QuotientAddGroup.mk : ZMod n → ZMod n ⧸ A) '' Dq_lifts) = Dq := by
      rw [← hπ_Dq]
      ext y
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, (he_mk x).symm.trans hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (he_mk x).trans hxy⟩⟩
    rw [hs_img, hd_img]
    exact hDq_comp
  exact ⟨Dq_lifts, AddSubgroup.isComplement_iff_quotient_stabilizer.mpr ⟨hq_comp, hAD⟩⟩

private lemma castHom_sub_val_modEq_zero_iff {n q d : ℕ} [NeZero n]
    (hq_dvd_n : q ∣ n) (hd_dvd_q : d ∣ q) (t t' : ZMod n) :
    (ZMod.castHom hq_dvd_n (ZMod q) t - ZMod.castHom hq_dvd_n (ZMod q) t').val ≡ 0 [MOD d] ↔
      (t - t').val ≡ 0 [MOD d] := by
  have hsub_eq : (ZMod.castHom hq_dvd_n (ZMod q) t - ZMod.castHom hq_dvd_n (ZMod q) t').val =
      (t - t').val % q := by
    rw [← map_sub, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [Nat.modEq_zero_iff_dvd, Nat.modEq_zero_iff_dvd, hsub_eq, Nat.dvd_mod_iff hd_dvd_q]

/-- Let `S` be an inverse-closed subset of `ZMod n \ {0}` (`n ≠ 0`) such that `S.ncard + 1 ∣ n`,
and let `m = (S₀.ncard).gcd (n / S₀.ncard)` where `S₀ = insert 0 S`. Suppose
`Nat.Coprime (S₀.ncard / m) (n / S₀.ncard)` and the translation stabilizer
`A = AddAction.stabilizer (ZMod n) S₀` satisfies `A.ncard = m`. For any system of coset
representatives `T₀ : Set (ZMod n)` of `S₀ / A` satisfying `∀ t ∈ T₀, t.val < n / m` and
`QuotientAddGroup.mk '' T₀ = QuotientAddGroup.mk '' S₀`, `SimpleGraph.circulantGraph S` admits an
efficient dominating set if and only if `¬ (t - t').val ≡ 0 [MOD S₀.ncard / m]` for all distinct
`t, t' ∈ T₀`. -/
theorem exists_isEfficientDominatingSet_circulantGraph_periodic_iff {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S) (hdvd : (S.ncard + 1) ∣ n)
    (hcop : Nat.Coprime ((insert (0 : ZMod n) S).ncard /
      ((insert (0 : ZMod n) S).ncard.gcd (n / (insert (0 : ZMod n) S).ncard)))
      (n / (insert (0 : ZMod n) S).ncard))
    (hA_card : (AddAction.stabilizer (ZMod n) (insert (0 : ZMod n) S) : Set (ZMod n)).ncard =
      (insert (0 : ZMod n) S).ncard.gcd (n / (insert (0 : ZMod n) S).ncard))
    {T₀ : Set (ZMod n)}
    (hT0_lt : ∀ t ∈ T₀, t.val < n /
      ((insert (0 : ZMod n) S).ncard.gcd (n / (insert (0 : ZMod n) S).ncard)))
    (hT0_coset :
      (QuotientAddGroup.mk :
          ZMod n → ZMod n ⧸ AddAction.stabilizer (ZMod n) (insert (0 : ZMod n) S)) '' T₀ =
      (QuotientAddGroup.mk :
          ZMod n → ZMod n ⧸ AddAction.stabilizer (ZMod n) (insert (0 : ZMod n) S)) ''
        insert (0 : ZMod n) S) :
    (∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) ↔
      ∀ t ∈ T₀, ∀ t' ∈ T₀, t ≠ t' →
        ¬ (t - t').val ≡ 0 [MOD (insert (0 : ZMod n) S).ncard /
          ((insert (0 : ZMod n) S).ncard.gcd (n / (insert (0 : ZMod n) S).ncard))] := by
  let S₀ : Set (ZMod n) := insert (0 : ZMod n) S
  let m : ℕ := S₀.ncard.gcd (n / S₀.ncard)
  let A : AddSubgroup (ZMod n) := AddAction.stabilizer (ZMod n) S₀
  have hS0_card : S₀.ncard = S.ncard + 1 := Set.ncard_insert_of_notMem h0 S.toFinite
  have hdvd₀ : S₀.ncard ∣ n := hS0_card ▸ hdvd
  have hm_dvd_S0 : m ∣ S₀.ncard := Nat.gcd_dvd_left _ _
  have hm_dvd_n : m ∣ n := hm_dvd_S0.trans hdvd₀
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_n (Nat.pos_of_ne_zero (NeZero.ne n))
  let q : ℕ := n / m
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hm_dvd_n)
    hm_pos
  have : NeZero q := ⟨Nat.ne_of_gt hq_pos⟩
  have hn_qm : n = q * m := (Nat.div_mul_cancel hm_dvd_n).symm
  have hq_dvd_n : q ∣ n := ⟨m, hn_qm⟩
  have hA_eq : A = AddSubgroup.zmultiples (q : ZMod n) :=
    eq_zmultiples_of_ncard_addSubgroup_zmod hn_qm hA_card
  let e : (ZMod n ⧸ A) ≃+ ZMod q :=
    (QuotientAddGroup.quotientAddEquivOfEq hA_eq).trans (zmodQuotientZMultiplesEquiv hq_dvd_n)
  let πHom : ZMod n →+* ZMod q := ZMod.castHom hq_dvd_n (ZMod q)
  have he_mk : ∀ x : ZMod n, e (QuotientAddGroup.mk x) = πHom x := fun _ ↦ rfl
  let Tq : Set (ZMod q) := πHom '' T₀
  have hT0_to_Tq : Tq = πHom '' S₀ := by
    change πHom '' T₀ = πHom '' S₀
    have h1 : πHom '' T₀ = e '' ((QuotientAddGroup.mk : ZMod n → ZMod n ⧸ A) '' T₀) := by
      ext y; simp [Set.mem_image, he_mk]
    have h2 : πHom '' S₀ = e '' ((QuotientAddGroup.mk : ZMod n → ZMod n ⧸ A) '' S₀) := by
      ext y; simp [Set.mem_image, he_mk]
    rw [h1, h2, hT0_coset]
  have hπ_inj : Set.InjOn πHom T₀ := castHom_injOn_val_lt hq_dvd_n hT0_lt
  have h0_mem_Tq : (0 : ZMod q) ∈ Tq := by
    rw [hT0_to_Tq]
    exact ⟨0, Set.mem_insert 0 S, map_zero πHom⟩
  have hsym_S0 : -S₀ = S₀ := by
    ext x
    simp only [S₀, Set.mem_neg, Set.mem_insert_iff, neg_eq_zero]
    rw [← Set.mem_neg, hsym]
  have hsym_Tq : -Tq = Tq := by
    rw [hT0_to_Tq]
    ext y
    simp only [Set.mem_neg, Set.mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦
        ⟨-x, by rw [← hsym_S0, Set.mem_neg, neg_neg]; exact hx, by rw [map_neg, hxy, neg_neg]⟩,
      fun ⟨x, hx, hxy⟩ ↦
        ⟨-x, by rw [← hsym_S0, Set.mem_neg, neg_neg]; exact hx, by rw [map_neg, hxy]⟩⟩
  let T : Set (ZMod q) := Tq \ {0}
  have h0T : (0 : ZMod q) ∉ T := fun h ↦ h.2 rfl
  have hsymT : -T = T := by
    ext y
    simp only [T, Set.mem_neg, Set.mem_sdiff, Set.mem_singleton_iff, neg_eq_zero]
    rw [← Set.mem_neg, hsym_Tq]
  have hT_insert : insert (0 : ZMod q) T = Tq := Set.insert_sdiff_singleton.trans
    (Set.insert_eq_of_mem h0_mem_Tq)
  have hTq_card : Tq.ncard = S₀.ncard / m := by
    rw [hT0_to_Tq]
    exact ncard_castHom_image_of_stabilizer hq_dvd_n hm_pos hA_eq hA_card
  have hT_card : T.ncard + 1 = S₀.ncard / m := by
    rw [← hTq_card, ← hT_insert, Set.ncard_insert_of_notMem h0T T.toFinite]
  have hdvd_q : (T.ncard + 1) ∣ q := by
    rw [hT_card]
    have hm_dvd_qm : m * (S₀.ncard / m) ∣ m * q := by
      rw [Nat.mul_div_cancel' hm_dvd_S0, mul_comm m q, ← hn_qm]
      exact hdvd₀
    exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hm_dvd_qm
  have hq_div : q / (T.ncard + 1) = n / S₀.ncard := by
    rw [hT_card]
    calc (n / m) / (S₀.ncard / m)
        = (n / m) * m / (S₀.ncard / m * m) := by rw [Nat.mul_div_mul_right _ _ hm_pos]
      _ = n / S₀.ncard := by rw [Nat.div_mul_cancel hm_dvd_n, Nat.div_mul_cancel hm_dvd_S0]
  have hcop_q : Nat.Coprime (T.ncard + 1) (q / (T.ncard + 1)) := by
    rw [hq_div, hT_card]
    exact hcop
  have hquot_equiv :
      (∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D) ↔
        (∃ Dq : Set (ZMod q), (SimpleGraph.circulantGraph T).IsEfficientDominatingSet Dq) := by
    refine ⟨fun ⟨D, hD⟩ ↦ ?_, fun ⟨Dq, hDq⟩ ↦ ?_⟩
    · have hcomp : AddSubgroup.IsComplement S₀ D :=
        (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mp hD
      have hq_comp := (AddSubgroup.isComplement_iff_quotient_stabilizer.mp hcomp).1
      rw [QuotientAddGroup.image_mk_add_coe] at hq_comp
      have he_comp := isComplement_map_addEquiv e hq_comp
      have hS0_img : e '' (QuotientAddGroup.mk '' S₀) = insert (0 : ZMod q) T := by
        rw [hT_insert, hT0_to_Tq]
        ext y; simp [Set.mem_image, he_mk]
      rw [hS0_img] at he_comp
      exact ⟨_, (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsymT).mpr
        he_comp⟩
    · have hDq_comp : AddSubgroup.IsComplement (πHom '' S₀) Dq := by
        rw [← hT0_to_Tq, ← hT_insert]
        exact (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsymT).mp hDq
      obtain ⟨D, hcomp⟩ := lift_isComplement_castHom hq_dvd_n hA_eq e he_mk hDq_comp
      exact ⟨D, (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mpr
        hcomp⟩
  rw [hquot_equiv, exists_isEfficientDominatingSet_circulantGraph_iff h0T hsymT hdvd_q hcop_q,
    hT_insert, hTq_card]
  have hdvd_m_q : (S₀.ncard / m) ∣ q := hT_card ▸ hdvd_q
  refine ⟨fun h t ht t' ht' hne ↦ ?_, fun h y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
  · rw [← castHom_sub_val_modEq_zero_iff hq_dvd_n hdvd_m_q t t']
    exact h (πHom t) ⟨t, ht, rfl⟩ (πHom t') ⟨t', ht', rfl⟩ fun heq ↦ hne (hπ_inj ht ht' heq)
  · rcases hy₁ with ⟨t, ht, rfl⟩
    rcases hy₂ with ⟨t', ht', rfl⟩
    rw [castHom_sub_val_modEq_zero_iff hq_dvd_n hdvd_m_q t t']
    exact h t ht t' ht' fun heq ↦ hne (congrArg πHom heq)

end Theorem35

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-degenerate witness in `ZMod 6`: `S = {1, 5}` satisfies `0 ∉ S`, `-S = S`,
`|S| + 1 = 3 ∣ 6`, `gcd(3, 2) = 1`, and `D = {0, 3}` is an efficient dominating set of
`SimpleGraph.circulantGraph S`. -/
theorem witness_dl_3_4_zmod_6 :
    let S : Set (ZMod 6) := ({1, 5} : Finset (ZMod 6))
    let D : Set (ZMod 6) := ({0, 3} : Finset (ZMod 6))
    (0 : ZMod 6) ∉ S ∧ -S = S ∧ (S.ncard + 1) ∣ 6 ∧
      Nat.Coprime (S.ncard + 1) (6 / (S.ncard + 1)) ∧
      (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D := by
  intro S D
  have h0 : (0 : ZMod 6) ∉ S := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    decide
  have hsym : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  have hcard : S.ncard = 2 := by
    rw [Set.ncard_coe_finset]
    decide
  have hcomp : AddSubgroup.IsComplement (insert (0 : ZMod 6) S) D := by
    rw [show insert (0 : ZMod 6) S = (({0, 1, 5} : Finset (ZMod 6)) : Set (ZMod 6)) by
      ext x; simp [S]]
    rw [AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  exact ⟨h0, hsym, by rw [hcard]; decide, by rw [hcard]; decide,
    (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mpr hcomp⟩

/-- Concrete non-degenerate periodic witness in `ZMod 12`: `S = {1, 5, 6, 7, 11}` has `|S₀| = 6`,
`m = gcd(6, 2) = 2`, `Nat.Coprime (6 / 2) 2`, periodic translation stabilizer `A = {0, 6}` of
cardinality `2` (`S₀.IsAddPeriodic`), coset representatives `T₀ = {0, 1, 5}`, and efficient
dominating set `D = {0, 3}`. -/
theorem witness_dl_3_5_zmod_12 :
    let S : Set (ZMod 12) := ({1, 5, 6, 7, 11} : Finset (ZMod 12))
    let S₀ : Set (ZMod 12) := insert (0 : ZMod 12) S
    let T₀ : Set (ZMod 12) := ({0, 1, 5} : Finset (ZMod 12))
    let D : Set (ZMod 12) := ({0, 3} : Finset (ZMod 12))
    (0 : ZMod 12) ∉ S ∧ -S = S ∧ (S.ncard + 1) ∣ 12 ∧
      Nat.Coprime (S₀.ncard / (S₀.ncard.gcd (12 / S₀.ncard))) (12 / S₀.ncard) ∧
      S₀.IsAddPeriodic ∧
      (AddAction.stabilizer (ZMod 12) S₀ : Set (ZMod 12)).ncard =
        S₀.ncard.gcd (12 / S₀.ncard) ∧
      (∀ t ∈ T₀, t.val < 12 / (S₀.ncard.gcd (12 / S₀.ncard))) ∧
      ((QuotientAddGroup.mk :
          ZMod 12 → ZMod 12 ⧸ AddAction.stabilizer (ZMod 12) S₀) '' T₀ =
        (QuotientAddGroup.mk :
          ZMod 12 → ZMod 12 ⧸ AddAction.stabilizer (ZMod 12) S₀) '' S₀) ∧
      (SimpleGraph.circulantGraph S).IsEfficientDominatingSet D := by
  intro S S₀ T₀ D
  have h0 : (0 : ZMod 12) ∉ S := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    decide
  have hsym : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  have hS_card : S.ncard = 5 := by
    rw [Set.ncard_coe_finset]
    decide
  have hS0_eq : S₀ = (({0, 1, 5, 6, 7, 11} : Finset (ZMod 12)) : Set (ZMod 12)) := by
    ext x; simp [S₀, S]
  have hS0_card : S₀.ncard = 6 := by
    rw [hS0_eq, Set.ncard_coe_finset]
    decide
  have h6_mem : (6 : ZMod 12) ∈ AddAction.stabilizer (ZMod 12) S₀ := by
    rw [AddAction.mem_stabilizer_iff, hS0_eq]
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x - 6, ?_, by ring⟩⟩
    · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [← hyx] <;> decide
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hstab : AddAction.stabilizer (ZMod 12) S₀ = AddSubgroup.zmultiples (6 : ZMod 12) := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · have hgS0 : g ∈ S₀ := AddAction.coe_stabilizer_subset_of_zero_mem (Set.mem_insert 0 S) hg
      rw [hS0_eq] at hgS0
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hgS0
      have hbad :
          ∀ a : ZMod 12, a ∈ S₀ → a + a ∉ S₀ → a ∈ AddAction.stabilizer (ZMod 12) S₀ → False := by
        intro a ha haa hstab_a
        have hmem : a + a ∈ a +ᵥ S₀ := ⟨a, ha, rfl⟩
        rw [AddAction.mem_stabilizer_iff.mp hstab_a] at hmem
        exact haa hmem
      rcases hgS0 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact AddSubgroup.zero_mem _
      · exact False.elim (hbad 1 (by rw [hS0_eq]; decide) (by rw [hS0_eq]; decide) hg)
      · exact False.elim (hbad 5 (by rw [hS0_eq]; decide) (by rw [hS0_eq]; decide) hg)
      · exact AddSubgroup.mem_zmultiples 6
      · exact False.elim (hbad 7 (by rw [hS0_eq]; decide) (by rw [hS0_eq]; decide) hg)
      · exact False.elim (hbad 11 (by rw [hS0_eq]; decide) (by rw [hS0_eq]; decide) hg)
    · rw [AddSubgroup.mem_zmultiples_iff] at hg
      rcases hg with ⟨k, rfl⟩
      exact (AddAction.stabilizer (ZMod 12) S₀).zsmul_mem h6_mem k
  have hper : S₀.IsAddPeriodic := by
    rw [Set.isAddPeriodic_iff]
    intro hbot
    have h6_bot : (6 : ZMod 12) ∈ (⊥ : AddSubgroup (ZMod 12)) := hbot ▸ h6_mem
    have h6_zero : (6 : ZMod 12) = 0 := AddSubgroup.mem_bot.mp h6_bot
    exact absurd h6_zero (by decide)
  have hA_card : (AddAction.stabilizer (ZMod 12) S₀ : Set (ZMod 12)).ncard = 2 := by
    rw [hstab, show (6 : ZMod 12) = ((6 : ℕ) : ZMod 12) from rfl,
      ncard_zmultiples_zmod (by norm_num : 6 ∣ 12)]
  have hT0_lt : ∀ t ∈ T₀, t.val < 12 / (S₀.ncard.gcd (12 / S₀.ncard)) := by
    rw [hS0_card]
    intro t ht
    simp only [T₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  have hT0_coset :
      (QuotientAddGroup.mk : ZMod 12 → ZMod 12 ⧸ AddAction.stabilizer (ZMod 12) S₀) '' T₀ =
      (QuotientAddGroup.mk : ZMod 12 → ZMod 12 ⧸ AddAction.stabilizer (ZMod 12) S₀) '' S₀ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [T₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨0, by rw [hS0_eq]; decide, rfl⟩
      · exact ⟨1, by rw [hS0_eq]; decide, rfl⟩
      · exact ⟨5, by rw [hS0_eq]; decide, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      have hsub : ∃ t ∈ T₀, s - t ∈ AddAction.stabilizer (ZMod 12) S₀ := by
        rw [hstab]
        rw [hS0_eq] at hs
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by simp [T₀], by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
        · exact ⟨1, by simp [T₀], by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
        · exact ⟨5, by simp [T₀], by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
        · exact ⟨0, by simp [T₀], by rw [sub_zero]; exact AddSubgroup.mem_zmultiples 6⟩
        · exact ⟨1, by simp [T₀], by
            rw [show (7 : ZMod 12) - 1 = 6 by decide]; exact AddSubgroup.mem_zmultiples 6⟩
        · exact ⟨5, by simp [T₀], by
            rw [show (11 : ZMod 12) - 5 = 6 by decide]; exact AddSubgroup.mem_zmultiples 6⟩
      rcases hsub with ⟨t, ht, hst⟩
      exact ⟨t, ht, QuotientAddGroup.eq.mpr (by rwa [neg_add_eq_sub])⟩
  have hcomp : AddSubgroup.IsComplement S₀ D := by
    rw [hS0_eq, AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  exact ⟨h0, hsym, by rw [hS_card]; decide, by rw [hS0_card]; decide, hper,
    by rw [hA_card, hS0_card]; decide, hT0_lt, hT0_coset,
    (SimpleGraph.isEfficientDominatingSet_circulantGraph_iff_isComplement hsym).mpr hcomp⟩

end Witnesses

end Papers.arxiv_2610_37167
