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

/-!
# Efficient Open Dominating Sets in Circulant and Abelian Cayley Graphs

Formalization of Section 4 (`Efficient open dominating sets`) of Yun-Ping Deng and Xuanlong Ma,
*Notes on efficient dominating sets and efficient open dominating sets in circulant graphs*
(`arXiv:2610.37167v2`,
`V3-Efficient-dominating-sets-cayley-graph.tex`), together with
non-vacuity witnesses and counterexamples demonstrating the necessity of the coprimality hypothesis
in Theorem 4.5(i) (`dl-3.11`).

## Main declarations

- **Characterization of efficient open dominating sets (Theorem 4.1, `\label{dl-3.6}`)**:
  `exists_circulantGraph_isEfficientOpenDominatingSet_iff`.
- **Existence criterion for circulant graphs (Theorem 4.2, `\label{dl-3.7}`)**:
  `exists_isEfficientOpenDominatingSet_circulantGraph_iff`.
- **Subgroup dichotomy (Corollary 4.3, first `\label{co-3.8}`)**:
  `exists_isEfficientOpenDominatingSet_circulantGraph_iff_exists_addSubgroup`,
  `not_exists_or_exists_addSubgroup_isEfficientOpenDominatingSet_circulantGraph`.
- **Cartesian product Cayley criterion (Corollary 4.4, second `\label{co-3.8}`)**:
  `exists_isEfficientOpenDominatingSet_addCayley_pi_iff`,
  `exists_isEfficientOpenDominatingSet_addCayley_fin_pi_iff`.
- **Structure of all efficient open dominating sets (Theorem 4.5, `\label{dl-3.11}`)**:
  `zsmul_add_mem_isEfficientOpenDominatingSet` (unconditional affine closure),
  `structure_of_isEfficientOpenDominatingSet_circulantGraph` (repaired with
  `Nat.Coprime S.ncard (n / S.ncard)`),
  `counterexample_dl_3_11_c4`, `counterexample_dl_3_11_c8`.
- **Non-vacuity witnesses**:
  `witness_dl_3_7_zmod_6`, `witness_co_4_4_fin_pi`.

## Source correspondence

- Section 4, Theorem 4.1 (`\label{dl-3.6}`, lines 512–518):
  `exists_circulantGraph_isEfficientOpenDominatingSet_iff`.
- Section 4, Theorem 4.2 (`\label{dl-3.7}`, lines 550–556):
  `exists_isEfficientOpenDominatingSet_circulantGraph_iff`.
- Section 4, Corollary 4.3 (first `\label{co-3.8}`, lines 561–568):
  `exists_isEfficientOpenDominatingSet_circulantGraph_iff_exists_addSubgroup`,
  `not_exists_or_exists_addSubgroup_isEfficientOpenDominatingSet_circulantGraph`.
- Section 4, Corollary 4.4 (second `\label{co-3.8}`, lines 576–585):
  `exists_isEfficientOpenDominatingSet_addCayley_pi_iff`,
  `exists_isEfficientOpenDominatingSet_addCayley_fin_pi_iff`.
- Section 4, Theorem 4.5 (`\label{dl-3.11}`, lines 590–602):
  `zsmul_add_mem_isEfficientOpenDominatingSet`,
  `structure_of_isEfficientOpenDominatingSet_circulantGraph`,
  `counterexample_dl_3_11_c4`, `counterexample_dl_3_11_c8`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2610_37167

/-! ### 1. Characterization of Efficient Open Dominating Sets -/

section Theorem41

/-- Let `D` be a subset of `ZMod n` (`n ≠ 0`) such that `D.ncard` divides `n` and is coprime to
`n / D.ncard`. Then `D` is an efficient open dominating set of some circulant graph
`SimpleGraph.circulantGraph S` (with `0 ∉ S` and `-S = S`) if and only if `Even D.ncard` and
`¬ (d - d').val ≡ 0 [MOD D.ncard]` for all distinct `d, d' ∈ D` (holding without assuming `D` is a
proper subset of `ZMod n`). -/
theorem exists_circulantGraph_isEfficientOpenDominatingSet_iff {n : ℕ} [NeZero n]
    {D : Set (ZMod n)} (hdvd : D.ncard ∣ n) (hcop : Nat.Coprime D.ncard (n / D.ncard)) :
    (∃ S : Set (ZMod n), (0 : ZMod n) ∉ S ∧ -S = S ∧
      (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) ↔
      Even D.ncard ∧ ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ¬ (d - d').val ≡ 0 [MOD D.ncard] := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, h0, hsym, hD⟩
    refine ⟨even_ncard_of_isEfficientOpenDominatingSet_circulantGraph hD,
      fun d hd d' hd' hne ↦ ?_⟩
    have hcomp : AddSubgroup.IsComplement D S :=
      ((SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement
        h0 hsym).mp hD).symm_set
    have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hcomp).2
    rw [Nat.card_zmod] at hmul
    have hD_pos : 0 < D.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
    have hS_card : S.ncard = n / D.ncard := by
      have hdiv := congrArg (· / D.ncard) hmul
      simpa [Nat.mul_div_right _ hD_pos] using hdiv.symm
    have hcop' : Nat.Coprime D.ncard S.ncard := hS_card ▸ hcop
    exact not_sub_val_modEq_zero_of_isComplement_coprime hcomp hcop' hd hd' hne
  · rintro ⟨heven, hmod⟩
    have h2_dvd_D : 2 ∣ D.ncard := even_iff_two_dvd.mp heven
    have h2_dvd_n : 2 ∣ n := h2_dvd_D.trans hdvd
    have hhalf_eq : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
      have h2n : n / 2 + n / 2 = n := by omega
      calc ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n)
          = ((n / 2 + n / 2 : ℕ) : ZMod n) := (Nat.cast_add _ _).symm
        _ = (n : ZMod n) := by rw [h2n]
        _ = 0 := ZMod.natCast_self n
    have hhalf_neg : -((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) :=
      neg_eq_iff_add_eq_zero.mpr hhalf_eq
    let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples (D.ncard : ZMod n)
    let c : ZMod n := ((n / 2 : ℕ) : ZMod n)
    let S : Set (ZMod n) := ({c} : Set (ZMod n)) + (H : Set (ZMod n))
    have h0S : (0 : ZMod n) ∉ S := by
      rintro ⟨x, hx, h, hh, hxh⟩
      rw [Set.mem_singleton_iff.mp hx] at hxh
      have hcH : c ∈ H := by
        have hneg : c = -h := eq_neg_of_add_eq_zero_left hxh
        rw [hneg]
        exact H.neg_mem hh
      have hmod0 : (c - 0).val ≡ 0 [MOD D.ncard] :=
        (sub_val_modEq_zero_iff_mem_zmultiples hdvd).mpr (by simpa only [sub_zero] using hcH)
      rw [sub_zero, Nat.modEq_zero_iff_dvd] at hmod0
      have hc_val : c.val = n / 2 := ZMod.val_natCast_of_lt (by
        have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        omega)
      rw [hc_val] at hmod0
      obtain ⟨k, hk⟩ := hmod0
      have h2_half : 2 * (n / 2) = n := Nat.mul_div_cancel' h2_dvd_n
      have hdiv_eq : n / D.ncard = 2 * k := by
        have hn_eq : n = D.ncard * (2 * k) := by
          calc n = 2 * (n / 2) := h2_half.symm
            _ = 2 * (D.ncard * k) := by rw [hk]
            _ = D.ncard * (2 * k) := by ring
        have hD_pos : 0 < D.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
        have hdiv := congrArg (· / D.ncard) hn_eq
        simpa [Nat.mul_div_right _ hD_pos] using hdiv
      have h2_dvd_q : 2 ∣ n / D.ncard := ⟨k, hdiv_eq⟩
      have h2_dvd_gcd : 2 ∣ D.ncard.gcd (n / D.ncard) := Nat.dvd_gcd h2_dvd_D h2_dvd_q
      rw [hcop] at h2_dvd_gcd
      omega
    have hsymS : -S = S := by
      ext x
      have hS_vadd : S = c +ᵥ (H : Set (ZMod n)) := by
        dsimp only [S]
        rw [Set.singleton_add]
        rfl
      rw [Set.mem_neg, hS_vadd]
      refine ⟨?_, ?_⟩
      · rintro ⟨h, hh, hxh⟩
        change c + h = -x at hxh
        have hx : x = c + (-h) := by
          calc x = -(-x) := (neg_neg x).symm
            _ = -(c + h) := by rw [← hxh]
            _ = (-c) + (-h) := neg_add c h
            _ = c + (-h) := by rw [hhalf_neg]
        exact ⟨-h, H.neg_mem hh, hx.symm⟩
      · rintro ⟨h, hh, rfl⟩
        refine ⟨-h, H.neg_mem hh, ?_⟩
        change c + (-h) = -(c + h)
        calc c + (-h) = (-c) + (-h) := by rw [hhalf_neg]
          _ = -(c + h) := (neg_add c h).symm
    have hcompHD : AddSubgroup.IsComplement (H : Set (ZMod n)) D :=
      (isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd hmod).symm_set
    have hcompSD : AddSubgroup.IsComplement S D := hcompHD.add_singleton_left c
    exact ⟨S, h0S, hsymS,
      (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement
        h0S hsymS).mpr hcompSD⟩

end Theorem41

/-! ### 2. Existence Criterion and Subgroup Dichotomy -/

section Theorem42AndCorollary43

/-- Let `S` be an inverse-closed subset of `ZMod n \ {0}` (`n ≠ 0`) such that `S.ncard` divides
`n` and is coprime to `n / S.ncard`. Then `SimpleGraph.circulantGraph S` admits an efficient open
dominating set if and only if `¬ (s - s').val ≡ 0 [MOD S.ncard]` for all distinct `s, s' ∈ S`. -/
theorem exists_isEfficientOpenDominatingSet_circulantGraph_iff {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S) (hdvd : S.ncard ∣ n)
    (hcop : Nat.Coprime S.ncard (n / S.ncard)) :
    (∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) ↔
      ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD S.ncard] := by
  refine ⟨fun ⟨D, hD⟩ s hs s' hs' hne ↦ ?_, fun hmod ↦ ?_⟩
  · have hcomp : AddSubgroup.IsComplement S D :=
      (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym).mp hD
    have hmul := (AddSubgroup.isComplement_iff_add_eq_and_ncard_mul.mp hcomp).2
    rw [Nat.card_zmod] at hmul
    have hS_pos : 0 < S.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
    have hD_card : D.ncard = n / S.ncard := by
      have hdiv := congrArg (· / S.ncard) hmul
      simpa [Nat.mul_div_right _ hS_pos] using hdiv.symm
    have hcop' : Nat.Coprime S.ncard D.ncard := hD_card ▸ hcop
    exact not_sub_val_modEq_zero_of_isComplement_coprime hcomp hcop' hs hs' hne
  · have hcomp : AddSubgroup.IsComplement S
        (AddSubgroup.zmultiples (S.ncard : ZMod n) : Set (ZMod n)) :=
      isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd hmod
    exact ⟨_, (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement
      h0 hsym).mpr hcomp⟩

/-- Under `0 ∉ S`, `-S = S`, `S.ncard ∣ n`, and `Nat.Coprime S.ncard (n / S.ncard)`,
`SimpleGraph.circulantGraph S` admits an efficient open dominating set if and only if it admits an
efficient open dominating set that is an additive subgroup of `ZMod n`. -/
theorem exists_isEfficientOpenDominatingSet_circulantGraph_iff_exists_addSubgroup
    {n : ℕ} [NeZero n] {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hdvd : S.ncard ∣ n) (hcop : Nat.Coprime S.ncard (n / S.ncard)) :
    (∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) ↔
      ∃ H : AddSubgroup (ZMod n),
        (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet (H : Set (ZMod n)) := by
  refine ⟨fun hex ↦ ?_, fun ⟨H, hH⟩ ↦ ⟨H, hH⟩⟩
  have hmod := (exists_isEfficientOpenDominatingSet_circulantGraph_iff h0 hsym hdvd hcop).mp hex
  refine ⟨AddSubgroup.zmultiples (S.ncard : ZMod n), ?_⟩
  rw [SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym]
  exact isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd hmod

/-- Under `0 ∉ S`, `-S = S`, `S.ncard ∣ n`, and `Nat.Coprime S.ncard (n / S.ncard)`,
`SimpleGraph.circulantGraph S` either admits no efficient open dominating set or admits an
efficient open dominating set that is an additive subgroup of `ZMod n`. -/
theorem not_exists_or_exists_addSubgroup_isEfficientOpenDominatingSet_circulantGraph
    {n : ℕ} [NeZero n] {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hdvd : S.ncard ∣ n) (hcop : Nat.Coprime S.ncard (n / S.ncard)) :
    (¬ ∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) ∨
      (∃ H : AddSubgroup (ZMod n),
        (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet (H : Set (ZMod n))) := by
  by_cases hex : ∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D
  · exact Or.inr
      ((exists_isEfficientOpenDominatingSet_circulantGraph_iff_exists_addSubgroup
        h0 hsym hdvd hcop).mp hex)
  · exact Or.inl hex

end Theorem42AndCorollary43

/-! ### 3. Product Cayley Graphs -/

section Corollary44

/-- For a nonempty index type `ι`, positive moduli `n i`, and inverse-closed subsets
`S i ⊆ ZMod (n i) \ {0}` with `(S i).ncard ∣ n i` and `Nat.Coprime (S i).ncard (n i / (S i).ncard)`,
the Cayley graph `SimpleGraph.addCayley (Set.univ.pi S)` admits an efficient open dominating set iff
`¬ (s - s').val ≡ 0 [MOD (S i).ncard]` for every `i` and distinct `s, s' ∈ S i`. -/
theorem exists_isEfficientOpenDominatingSet_addCayley_pi_iff {ι : Type*} [Nonempty ι]
    {n : ι → ℕ} [∀ i, NeZero (n i)] {S : ∀ i, Set (ZMod (n i))}
    (h0 : ∀ i, (0 : ZMod (n i)) ∉ S i) (hsym : ∀ i, -(S i) = S i)
    (hdvd : ∀ i, (S i).ncard ∣ n i)
    (hcop : ∀ i, Nat.Coprime (S i).ncard (n i / (S i).ncard)) :
    (∃ D : Set (∀ i, ZMod (n i)),
      (SimpleGraph.addCayley (Set.univ.pi S)).IsEfficientOpenDominatingSet D) ↔
      ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (S i).ncard] := by
  have h0_pi : (0 : ∀ i, ZMod (n i)) ∉ Set.univ.pi S := by
    intro hmem
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact h0 i₀ (hmem i₀ trivial)
  have hsym_pi : -(Set.univ.pi S) = Set.univ.pi S := by
    ext x
    simp only [Set.mem_neg, Set.mem_pi, Set.mem_univ, forall_true_left, Pi.neg_apply]
    refine forall_congr' fun i ↦ ?_
    rw [← Set.mem_neg, hsym i]
  have hiff_pi :
      (∃ D : Set (∀ i, ZMod (n i)),
        (SimpleGraph.addCayley (Set.univ.pi S)).IsEfficientOpenDominatingSet D) ↔
        ∃ D : Set (∀ i, ZMod (n i)), AddSubgroup.IsComplement (Set.univ.pi S) D := by
    refine exists_congr fun D ↦ ?_
    exact SimpleGraph.isEfficientOpenDominatingSet_addCayley_iff_isComplement h0_pi hsym_pi
  rw [hiff_pi, AddSubgroup.isComplement_univ_pi_iff]
  refine forall_congr' fun i ↦ ?_
  have hiff_i :
      (∃ Dᵢ : Set (ZMod (n i)), AddSubgroup.IsComplement (S i) Dᵢ) ↔
        ∃ Dᵢ : Set (ZMod (n i)),
          (SimpleGraph.circulantGraph (S i)).IsEfficientOpenDominatingSet Dᵢ := by
    refine exists_congr fun Dᵢ ↦ ?_
    exact (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement
      (h0 i) (hsym i)).symm
  rw [hiff_i]
  exact exists_isEfficientOpenDominatingSet_circulantGraph_iff (h0 i) (hsym i) (hdvd i) (hcop i)

/-- Finite-product form for `Fin k` (`[NeZero k]`, `k ≥ 1`): `SimpleGraph.addCayley (Set.univ.pi S)`
on `∀ i : Fin k, ZMod (n i)` admits an efficient open dominating set if and only if
`¬ (s - s').val ≡ 0 [MOD (S i).ncard]` for every `i : Fin k` and all distinct `s, s' ∈ S i`. -/
theorem exists_isEfficientOpenDominatingSet_addCayley_fin_pi_iff {k : ℕ} [NeZero k]
    {n : Fin k → ℕ} [∀ i, NeZero (n i)] {S : ∀ i : Fin k, Set (ZMod (n i))}
    (h0 : ∀ i, (0 : ZMod (n i)) ∉ S i) (hsym : ∀ i, -(S i) = S i)
    (hdvd : ∀ i, (S i).ncard ∣ n i)
    (hcop : ∀ i, Nat.Coprime (S i).ncard (n i / (S i).ncard)) :
    (∃ D : Set (∀ i : Fin k, ZMod (n i)),
      (SimpleGraph.addCayley (Set.univ.pi S)).IsEfficientOpenDominatingSet D) ↔
      ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (S i).ncard] :=
  exists_isEfficientOpenDominatingSet_addCayley_pi_iff h0 hsym hdvd hcop

end Corollary44

/-! ### 4. Structure of All Efficient Open Dominating Sets -/

section Theorem45

/-- Unconditional affine closure of efficient open dominating sets: for any efficient open
dominating set `D` of `SimpleGraph.circulantGraph S` (`0 ∉ S`, `-S = S`), any `l : ZMod n`, and any
`k : ℤ` coprime to `D.ncard`, the affine image `(k • ·) '' D + {l}` is also an efficient open
dominating set. This holds without assuming `Nat.Coprime S.ncard (n / S.ncard)`. -/
theorem zsmul_add_mem_isEfficientOpenDominatingSet {n : ℕ} [NeZero n] {S D : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D)
    (l : ZMod n) {k : ℤ} (hk : IsCoprime k (D.ncard : ℤ)) :
    (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet
      ((k • ·) '' D + ({l} : Set (ZMod n))) := by
  have hcomp : AddSubgroup.IsComplement S D :=
    (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym).mp hD
  have hcomp_mul : AddSubgroup.IsComplement S ((k • ·) '' D) :=
    (isComplement_zsmul_of_isCoprime_ncard hcomp.symm_set hk).symm_set
  have hcomp_add : AddSubgroup.IsComplement S ((k • ·) '' D + ({l} : Set (ZMod n))) :=
    hcomp_mul.add_singleton_right l
  exact (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement
    h0 hsym).mpr hcomp_add

/-- Repaired structural characterization under `Nat.Coprime S.ncard (n / S.ncard)`: assume `0 ∉ S`,
`-S = S`, `Nat.Coprime S.ncard (n / S.ncard)`, and that `SimpleGraph.circulantGraph S` admits an
efficient open dominating set. Letting `𝔻` be the collection of all efficient open dominating sets
of `SimpleGraph.circulantGraph S`:
1. `{ {i} + S.ncard • ℤ_n | i < S.ncard } ⊆ 𝔻` and every `D ∈ 𝔻` has the form
   `{ i + k_i * (n / S.ncard) | i < n / S.ncard }` for some function `k : ℕ → ℕ` satisfying
   `∀ i < n / S.ncard, k i < S.ncard`;
2. For any `D ∈ 𝔻`, `l : ZMod n`, and `k : ℤ` coprime to `D.ncard`, the affine image
   `(k • ·) '' D + {l}` belongs to `𝔻`. -/
theorem structure_of_isEfficientOpenDominatingSet_circulantGraph {n : ℕ} [NeZero n]
    {S : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ S) (hsym : -S = S)
    (hcop : Nat.Coprime S.ncard (n / S.ncard))
    (hex : ∃ D : Set (ZMod n), (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D) :
    let 𝔻 : Set (Set (ZMod n)) :=
      {D : Set (ZMod n) | (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D}
    ((fun i : ℕ ↦ ({(i : ZMod n)} : Set (ZMod n)) +
        (AddSubgroup.zmultiples (S.ncard : ZMod n) : Set (ZMod n))) '' Set.Iio S.ncard ⊆ 𝔻) ∧
      (𝔻 ⊆ {D : Set (ZMod n) | ∃ k : ℕ → ℕ, (∀ i < n / S.ncard, k i < S.ncard) ∧
        D = (fun i : ℕ ↦
          (i : ZMod n) + (k i : ZMod n) * ((n / S.ncard : ℕ) : ZMod n)) ''
            Set.Iio (n / S.ncard)}) ∧
      (∀ D ∈ 𝔻, ∀ (l : ZMod n) (k : ℤ), IsCoprime k (D.ncard : ℤ) →
        ((k • ·) '' D + ({l} : Set (ZMod n))) ∈ 𝔻) := by
  intro 𝔻
  obtain ⟨D₀, hD₀⟩ := hex
  have hn_eq : n = S.ncard * D₀.ncard :=
    card_eq_of_isEfficientOpenDominatingSet_circulantGraph h0 hsym hD₀
  have hdvd : S.ncard ∣ n := ⟨D₀.ncard, hn_eq⟩
  have hS_pos : 0 < S.ncard := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmodS : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD S.ncard] :=
    (exists_isEfficientOpenDominatingSet_circulantGraph_iff h0 hsym hdvd hcop).mp ⟨D₀, hD₀⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    have hcomp : AddSubgroup.IsComplement S
        (AddSubgroup.zmultiples (S.ncard : ZMod n) : Set (ZMod n)) :=
      isComplement_zmultiples_of_not_sub_val_modEq_zero hdvd hmodS
    have hcomp_coset : AddSubgroup.IsComplement S
        (({(i : ZMod n)} : Set (ZMod n)) +
          (AddSubgroup.zmultiples (S.ncard : ZMod n) : Set (ZMod n))) := by
      rw [add_comm]
      exact hcomp.add_singleton_right (i : ZMod n)
    exact (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement
      h0 hsym).mpr hcomp_coset
  · intro D hD
    have hD_card : D.ncard = n / S.ncard := by
      have hn := card_eq_of_isEfficientOpenDominatingSet_circulantGraph h0 hsym hD
      have hdiv := congrArg (· / S.ncard) hn
      simpa [Nat.mul_div_right _ hS_pos] using hdiv.symm
    have hDdvd : D.ncard ∣ n := hD_card ▸ Nat.div_dvd_of_dvd hdvd
    have hD_pos : 0 < D.ncard := Nat.pos_of_dvd_of_pos hDdvd (Nat.pos_of_ne_zero (NeZero.ne n))
    have hDcop : Nat.Coprime D.ncard (n / D.ncard) := by
      rw [hD_card, Nat.div_div_self hdvd (NeZero.ne n)]
      exact hcop.symm
    have hmodD : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → ¬ (d - d').val ≡ 0 [MOD D.ncard] :=
      ((exists_circulantGraph_isEfficientOpenDominatingSet_iff hDdvd hDcop).mp ⟨S, h0, hsym, hD⟩).2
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
      fun i ↦ if hi : i < n / S.ncard then (g ⟨i, hD_card ▸ hi⟩).1.val / D.ncard else 0
    have hk_eq : ∀ i (hi : i < n / S.ncard), k i = (g ⟨i, hD_card ▸ hi⟩).1.val / D.ncard :=
      fun i hi ↦ by dsimp only [k]; split_ifs; rfl
    refine ⟨k, fun i hi ↦ ?_, Set.Subset.antisymm (fun d hd ↦ ?_) ?_⟩
    · rw [hk_eq i hi]
      have hlt_n : (g ⟨i, hD_card ▸ hi⟩).1.val < n := ZMod.val_lt _
      have hlt_mul : (g ⟨i, hD_card ▸ hi⟩).1.val < S.ncard * D.ncard := by
        calc (g ⟨i, hD_card ▸ hi⟩).1.val < n := hlt_n
          _ = S.ncard * D.ncard := by rw [hD_card, Nat.mul_div_cancel' hdvd]
      exact (Nat.div_lt_iff_lt_mul hD_pos).mpr hlt_mul
    · refine ⟨d.val % D.ncard, hD_card ▸ Nat.mod_lt _ hD_pos, ?_⟩
      have hlt_q : d.val % D.ncard < n / S.ncard := hD_card ▸ Nat.mod_lt _ hD_pos
      dsimp only
      rw [hk_eq _ hlt_q]
      have hg_eq : (g ⟨d.val % D.ncard, hD_card ▸ hlt_q⟩).1 = d :=
        hmod_val _ (g ⟨d.val % D.ncard, hD_card ▸ hlt_q⟩).2 d hd
          (congrArg Fin.val (hg ⟨d.val % D.ncard, hD_card ▸ hlt_q⟩))
      rw [hg_eq]
      have hdiv_mod : d.val % D.ncard + d.val / D.ncard * D.ncard = d.val := by
        rw [mul_comm, Nat.mod_add_div]
      calc ((d.val % D.ncard : ℕ) : ZMod n) +
            ((d.val / D.ncard : ℕ) : ZMod n) * ((n / S.ncard : ℕ) : ZMod n)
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
          ((n / S.ncard : ℕ) : ZMod n)) = x.1 := by
        have hdiv_mod : i + x.1.val / D.ncard * D.ncard = x.1.val := by
          rw [← hx_rem, mul_comm, Nat.mod_add_div]
        calc ((i : ZMod n) + ((x.1.val / D.ncard : ℕ) : ZMod n) * ((n / S.ncard : ℕ) : ZMod n))
            = ((i + x.1.val / D.ncard * D.ncard : ℕ) : ZMod n) := by
                rw [hD_card]
                push_cast
                ring
          _ = (x.1.val : ZMod n) := by rw [hdiv_mod]
          _ = x.1 := ZMod.natCast_zmod_val x.1
      rw [hx_eq]
      exact x.2
  · intro D hD l k hk
    exact zsmul_add_mem_isEfficientOpenDominatingSet h0 hsym hD l hk

end Theorem45

/-! ### 5. Counterexamples to the Unguarded Coset/Digit Structure and Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Counterexample 1 without coprimality: on `ZMod 4` with `S = {1, 3}` (`0 ∉ S`, `-S = S`),
`SimpleGraph.circulantGraph S` (`≅ C_4`) admits the efficient open dominating set `D = {0, 1}`,
yet the coset `{(0 : ZMod 4)} + 2 • ℤ_4 = {0, 2}` is not an efficient open dominating set. -/
theorem counterexample_dl_3_11_c4 :
    let S : Set (ZMod 4) := ({1, 3} : Finset (ZMod 4))
    let D : Set (ZMod 4) := ({0, 1} : Finset (ZMod 4))
    (0 : ZMod 4) ∉ S ∧ -S = S ∧
      (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D ∧
      ¬ (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet
        (({(0 : ZMod 4)} : Set (ZMod 4)) +
          (AddSubgroup.zmultiples (S.ncard : ZMod 4) : Set (ZMod 4))) := by
  intro S D
  have h0 : (0 : ZMod 4) ∉ S := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    decide
  have hsym : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  have hS_card : S.ncard = 2 := by
    rw [Set.ncard_coe_finset]
    decide
  have hcomp : AddSubgroup.IsComplement S D := by
    rw [AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  have hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D :=
    (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym).mpr hcomp
  have hcoset_eq :
      (({(0 : ZMod 4)} : Set (ZMod 4)) +
        (AddSubgroup.zmultiples (S.ncard : ZMod 4) : Set (ZMod 4))) =
      (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) := by
    rw [hS_card]
    ext x
    rw [Set.singleton_zero, zero_add]
    simp only [SetLike.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rw [← sub_zero x,
      ← sub_val_modEq_zero_iff_mem_zmultiples (m := 2) (by norm_num : 2 ∣ 4)]
    fin_cases x <;> decide
  have hnot : ¬ (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet
      (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) := by
    rw [SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym,
      AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  exact ⟨h0, hsym, hD, hcoset_eq ▸ hnot⟩

/-- Counterexample 2 without coprimality: on `ZMod 8` with `S = {1, 7}` (`0 ∉ S`, `-S = S`),
`SimpleGraph.circulantGraph S` (`≅ C_8`) admits the efficient open dominating set
`D = {0, 1, 4, 5}`, yet both inclusions fail: `0 + |S|ℤ_8 = {0, 2, 4, 6}` is not an efficient
open dominating set, and `D` does not have the form `{i + k_i * (8 / |S|) | i < 8 / |S|}`
(since `0 ≡ 4 [MOD 4]`). -/
theorem counterexample_dl_3_11_c8 :
    let S : Set (ZMod 8) := ({1, 7} : Finset (ZMod 8))
    let D : Set (ZMod 8) := ({0, 1, 4, 5} : Finset (ZMod 8))
    (0 : ZMod 8) ∉ S ∧ -S = S ∧
      (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D ∧
      ¬ (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet
        (({(0 : ZMod 8)} : Set (ZMod 8)) +
          (AddSubgroup.zmultiples (S.ncard : ZMod 8) : Set (ZMod 8))) ∧
      ¬ (∃ k : ℕ → ℕ, (∀ i < 8 / S.ncard, k i < S.ncard) ∧
        D = (fun i : ℕ ↦ (i : ZMod 8) + (k i : ZMod 8) * ((8 / S.ncard : ℕ) : ZMod 8)) ''
          Set.Iio (8 / S.ncard)) := by
  intro S D
  have h0 : (0 : ZMod 8) ∉ S := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    decide
  have hsym : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  have hS_card : S.ncard = 2 := by
    rw [Set.ncard_coe_finset]
    decide
  have hcomp : AddSubgroup.IsComplement S D := by
    rw [AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  have hD : (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D :=
    (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym).mpr hcomp
  have hcoset_eq :
      (({(0 : ZMod 8)} : Set (ZMod 8)) +
        (AddSubgroup.zmultiples (S.ncard : ZMod 8) : Set (ZMod 8))) =
      (({0, 2, 4, 6} : Finset (ZMod 8)) : Set (ZMod 8)) := by
    rw [hS_card]
    ext x
    rw [Set.singleton_zero, zero_add]
    simp only [SetLike.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rw [← sub_zero x,
      ← sub_val_modEq_zero_iff_mem_zmultiples (m := 2) (by norm_num : 2 ∣ 8)]
    fin_cases x <;> decide
  have hnot_coset : ¬ (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet
      (({0, 2, 4, 6} : Finset (ZMod 8)) : Set (ZMod 8)) := by
    rw [SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym,
      AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  have hnot_rep : ¬ (∃ k : ℕ → ℕ, (∀ i < 8 / S.ncard, k i < S.ncard) ∧
      D = (fun i : ℕ ↦ (i : ZMod 8) + (k i : ZMod 8) * ((8 / S.ncard : ℕ) : ZMod 8)) ''
        Set.Iio (8 / S.ncard)) := by
    rw [hS_card]
    rintro ⟨k, hk, hkD⟩
    have h_inj : ∀ x ∈ D, ∀ y ∈ D, x.val % 4 = y.val % 4 → x = y := by
      intro x hx y hy hxy
      rw [hkD] at hx hy
      rcases hx with ⟨ix, hix, rfl⟩
      rcases hy with ⟨iy, hiy, rfl⟩
      simp only [Set.mem_Iio] at hix hiy
      have hix_val : ((ix : ZMod 8) + (k ix : ZMod 8) * ((8 / 2 : ℕ) : ZMod 8)).val % 4 = ix := by
        have hkx : k ix < 2 := hk ix hix
        have h82 : (8 / 2 : ℕ) = 4 := rfl
        rw [h82, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
        omega
      have hiy_val : ((iy : ZMod 8) + (k iy : ZMod 8) * ((8 / 2 : ℕ) : ZMod 8)).val % 4 = iy := by
        have hky : k iy < 2 := hk iy hiy
        have h82 : (8 / 2 : ℕ) = 4 := rfl
        rw [h82, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
        omega
      rw [hix_val, hiy_val] at hxy
      subst hxy
      rfl
    have h04 : (0 : ZMod 8) = 4 := h_inj 0 (by simp [D]) 4 (by simp [D]) (by decide)
    exact absurd h04 (by decide)
  exact ⟨h0, hsym, hD, hcoset_eq ▸ hnot_coset, hnot_rep⟩

/-- Concrete non-degenerate witness in `ZMod 6`: `S = {1, 3, 5}` satisfies `0 ∉ S`, `-S = S`,
`|S| = 3 ∣ 6`, `gcd(3, 2) = 1`, and `D = {0, 3}` is an efficient open dominating set of
`SimpleGraph.circulantGraph S`. -/
theorem witness_dl_3_7_zmod_6 :
    let S : Set (ZMod 6) := ({1, 3, 5} : Finset (ZMod 6))
    let D : Set (ZMod 6) := ({0, 3} : Finset (ZMod 6))
    (0 : ZMod 6) ∉ S ∧ -S = S ∧ S.ncard ∣ 6 ∧ Nat.Coprime S.ncard (6 / S.ncard) ∧
      (SimpleGraph.circulantGraph S).IsEfficientOpenDominatingSet D := by
  intro S D
  have h0 : (0 : ZMod 6) ∉ S := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    decide
  have hsym : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  have hS_card : S.ncard = 3 := by
    rw [Set.ncard_coe_finset]
    decide
  have hcomp : AddSubgroup.IsComplement S D := by
    rw [AddSubgroup.isComplement_coe_iff_add_eq_and_card_mul]
    decide
  exact ⟨h0, hsym, by rw [hS_card]; decide, by rw [hS_card]; decide,
    (SimpleGraph.isEfficientOpenDominatingSet_circulantGraph_iff_isComplement h0 hsym).mpr hcomp⟩

/-- Concrete non-degenerate witness on `ZMod 6 × ZMod 12` (`Fin 2 → ...` with `n = ![6, 12]`):
`S₀ = {1, 3, 5} ⊆ ZMod 6` and `S₁ = {1, 6, 11} ⊆ ZMod 12` satisfy all hypotheses of
`exists_isEfficientOpenDominatingSet_addCayley_fin_pi_iff`, and the product Cayley graph admits an
efficient open dominating set. -/
theorem witness_co_4_4_fin_pi :
    let n : Fin 2 → ℕ := ![6, 12]
    let S : ∀ i : Fin 2, Set (ZMod (n i)) :=
      fun i ↦ match i with
        | 0 => (({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6))
        | 1 => (({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12))
    (∀ i, (0 : ZMod (n i)) ∉ S i) ∧ (∀ i, -(S i) = S i) ∧
      (∀ i, (S i).ncard ∣ n i) ∧ (∀ i, Nat.Coprime (S i).ncard (n i / (S i).ncard)) ∧
      (∃ D : Set (∀ i : Fin 2, ZMod (n i)),
        (SimpleGraph.addCayley (Set.univ.pi S)).IsEfficientOpenDominatingSet D) := by
  intro n S
  have : ∀ i : Fin 2, NeZero (n i) := fun i ↦ by
    fin_cases i
    · exact ⟨by decide⟩
    · exact ⟨by decide⟩
  have h0 : ∀ i, (0 : ZMod (n i)) ∉ S i := by
    intro i; fin_cases i
    · change (0 : ZMod 6) ∉ (({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6))
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; decide
    · change (0 : ZMod 12) ∉ (({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12))
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; decide
  have hsym : ∀ i, -(S i) = S i := by
    intro i; fin_cases i
    · change -(({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6)) =
        (({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6))
      ext x
      simp only [Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      revert x
      decide
    · change -(({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12)) =
        (({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12))
      ext x
      simp only [Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      revert x
      decide
  have hS0_card : (S 0).ncard = 3 := by
    change (({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6)).ncard = 3
    rw [Set.ncard_coe_finset]; decide
  have hS1_card : (S 1).ncard = 3 := by
    change (({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12)).ncard = 3
    rw [Set.ncard_coe_finset]; decide
  have hdvd : ∀ i, (S i).ncard ∣ n i := by
    intro i; fin_cases i
    · rw [hS0_card]; decide
    · rw [hS1_card]; decide
  have hcop : ∀ i, Nat.Coprime (S i).ncard (n i / (S i).ncard) := by
    intro i; fin_cases i
    · rw [hS0_card]; decide
    · rw [hS1_card]; decide
  have hmod : ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i, s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (S i).ncard] := by
    intro i; fin_cases i
    · change ∀ s ∈ (({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6)),
        ∀ s' ∈ (({1, 3, 5} : Finset (ZMod 6)) : Set (ZMod 6)),
          s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (S 0).ncard]
      rw [hS0_card]
      intro s hs s' hs' hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs hs'
      rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · change ∀ s ∈ (({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12)),
        ∀ s' ∈ (({1, 6, 11} : Finset (ZMod 12)) : Set (ZMod 12)),
          s ≠ s' → ¬ (s - s').val ≡ 0 [MOD (S 1).ncard]
      rw [hS1_card]
      intro s hs s' hs' hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs hs'
      rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
  exact ⟨h0, hsym, hdvd, hcop,
    (exists_isEfficientOpenDominatingSet_addCayley_fin_pi_iff h0 hsym hdvd hcop).mpr hmod⟩

end ErrataAndWitnesses

end Papers.arxiv_2610_37167
