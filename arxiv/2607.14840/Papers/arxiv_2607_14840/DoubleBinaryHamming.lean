module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Covering Sequences and
   Covering-Sequences Codes", arXiv:2607.14840 (v2), https://arxiv.org/abs/2607.14840. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14840.BinaryConstructions

/-!
# Degenerated Cyclic Orbits of Double Binary Hamming Codes

Formalization of the degenerated-orbit bound for the two-fold interleaved binary cyclic Hamming
code $\mathcal{H}_2(r)^{(2)}$ (`CoverCyclic.tex`, Section 5, Example 1, lines 664–666)
of Tuvi Etzion, *"Covering Sequences and Covering-Sequences Codes"* (`arXiv:2607.14840v2`):

* `card_degenerated_orbits_doubleBinaryHammingCode_le`: for `2 ≤ r` and any finite set `T` of
  pairwise cyclically inequivalent codewords of `interleaveCode 2 (binaryCyclicHammingCode r α)`,
  the number of degenerated orbits satisfies
  `(T.filter IsDegenerated).card ≤ 2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))`.
  As documented in `README.md ## Formalization Notes` and verified in
  `ErrataCounterexamples.lean`, `CoverCyclic.tex:664-667` asserts `< 2 ^ (2 ^ r - 2 * r - 1) +`
  `2 ^ (2 ^ (r - 1))` by equating degenerated orbits of `doubleBinaryHammingCode r α` with
  orbits of `binaryCyclicHammingCode r α`, which omits even-period degenerated orbits (already at
  `r = 2`) and fails for `r ≥ 5`; the repaired bound preserves the lower-order asymptotic scale
  and optimality factor against the leading full-period term.

## Source correspondence

* `CoverCyclic.tex`, Section 5, Example 1 (lines 664–666): odd-period orbits dividing
  `2 ^ r - 1` inject via Frobenius squaring into cyclic orbits of `binaryCyclicHammingCode r α`,
  while even-period orbits have minimal period `2 * d ≤ 2 * (2 ^ r - 1) / 3`.

-/

public section

open Finset Function InformationTheory TauCeti

namespace Papers.arxiv_2607_14840

section DoubleBinaryHammingOrbits

private noncomputable def doubleBinaryListsLt : ℕ → Finset (List (ZMod 2))
  | 0 => ∅
  | m + 1 =>
      doubleBinaryListsLt m ∪ ((Finset.univ : Finset (Fin m → ZMod 2)).image List.ofFn)

private lemma card_doubleBinaryListsLt (M : ℕ) : (doubleBinaryListsLt M).card ≤ 2 ^ M - 1 := by
  induction M with
  | zero => simp [doubleBinaryListsLt]
  | succ m ih =>
    calc (doubleBinaryListsLt (m + 1)).card
        ≤ (doubleBinaryListsLt m).card +
            ((Finset.univ : Finset (Fin m → ZMod 2)).image List.ofFn).card :=
          Finset.card_union_le _ _
      _ ≤ (2 ^ m - 1) + 2 ^ m := by
          have h2 : ((Finset.univ : Finset (Fin m → ZMod 2)).image List.ofFn).card ≤ 2 ^ m :=
            (Finset.card_image_le).trans (by simp [ZMod.card])
          omega
      _ = 2 ^ (m + 1) - 1 := by
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']; omega

private lemma mem_doubleBinaryListsLt {M : ℕ} {p : List (ZMod 2)} (hp : p.length < M) :
    p ∈ doubleBinaryListsLt M := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [doubleBinaryListsLt, Finset.mem_union]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
    · exact Or.inl (ih hlt)
    · refine Or.inr (Finset.mem_image.mpr ⟨fun i : Fin m ↦ p[i.1]'(by omega),
        Finset.mem_univ _, ?_⟩)
      refine List.ext_getElem (by simp [heq]) fun i hi₁ hi₂ ↦ by simp

/-- **Repaired degenerated-orbit bound for double binary Hamming codes
(`CoverCyclic.tex:664-666`)**: for any finite set `T` of pairwise cyclically inequivalent
codewords of `interleaveCode 2 (binaryCyclicHammingCode r α)` (`2 ≤ r`), the number of degenerated
orbits satisfies `(T.filter IsDegenerated).card ≤ 2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))`
(splitting odd-period orbits dividing `2 ^ r - 1`, which inject into cyclic orbits of
`binaryCyclicHammingCode r α`, from even-period orbits of minimal period
`2 * d ≤ 2 * (2 ^ r - 1) / 3`). Note: `CoverCyclic.tex:665-666` omits even-period degenerated
orbits and states `< 2 ^ (2 ^ r - 2 * r - 1) + 2 ^ (2 ^ (r - 1))`, which fails for `r ≥ 5`;
see `ErrataCounterexamples.lean` and `README.md ## Formalization Notes`. -/
theorem card_degenerated_orbits_doubleBinaryHammingCode_le
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2))) [DecidablePred (IsDegenerated (α := ZMod 2))]
    (hTsub : ∀ c ∈ T, ∃ v ∈ interleaveCode 2 (binaryCyclicHammingCode r α), c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    (T.filter IsDegenerated).card ≤
      2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1)) := by
  classical
  set n := 2 ^ r - 1
  have hn_pos : 0 < n := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    omega
  have hn_odd : Odd n := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    refine ⟨2 ^ (r - 1) - 1, ?_⟩
    have hp : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    omega
  have hc_len : ∀ c ∈ T, c.length = n * 2 := by
    intro c hc; obtain ⟨v, _, rfl⟩ := hTsub c hc; simp [n]
  let D := T.filter IsDegenerated
  let Dodd := D.filter (fun c ↦ InformationTheory.minimalPeriod c ∣ n)
  let Deven := D.filter (fun c ↦ ¬ (InformationTheory.minimalPeriod c ∣ n))
  have hD_split : Dodd.card + Deven.card = D.card := by
    have hs := Finset.sum_filter_add_sum_filter_not D
      (fun c ↦ InformationTheory.minimalPeriod c ∣ n) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
    exact hs
  have hodd_bound : Dodd.card ≤ 2 ^ (2 ^ r - 1 - r) / n + 2 ^ (2 ^ (r - 1)) - 1 := by
    let T' : Finset (List (ZMod 2)) := Dodd.image (fun c ↦ c.take n)
    have hper_Dodd : ∀ c ∈ Dodd, HasPeriod c n := by
      intro c hc
      have hcD : c ∈ D := (Finset.mem_filter.mp hc).1
      have hcT : c ∈ T := (Finset.mem_filter.mp hcD).1
      have hdvd_n : InformationTheory.minimalPeriod c ∣ n := (Finset.mem_filter.mp hc).2
      have hlen : c.length = n * 2 := hc_len c hcT
      have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [hasPeriod_iff_forall_getElem hcne]
      obtain ⟨_, _, hget⟩ := (hasPeriod_iff_forall_getElem hcne).mp (hasPeriod_minimalPeriod hcne)
      refine ⟨hn_pos, by rw [hlen]; exact dvd_mul_of_dvd_left dvd_rfl 2, fun i hi ↦ ?_⟩
      rw [hget i hi, hget (i % n) (Nat.lt_of_lt_of_le (Nat.mod_lt i hn_pos) (by omega))]
      congr 1; exact (Nat.mod_mod_of_dvd i hdvd_n).symm
    have hrep_Dodd : ∀ c ∈ Dodd, c = c.take n ++ c.take n := by
      intro c hc
      have hcD : c ∈ D := (Finset.mem_filter.mp hc).1
      have hcT : c ∈ T := (Finset.mem_filter.mp hcD).1
      have hlen : c.length = n * 2 := hc_len c hcT
      have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨_, _, hget_n⟩ := (hasPeriod_iff_forall_getElem hcne).mp (hper_Dodd c hc)
      refine List.ext_getElem (by simp [List.length_take, hlen]; omega) fun i hi₁ hi₂ ↦ ?_
      rcases lt_or_ge i n with hlt | hge
      · rw [List.getElem_append_left (by simp [List.length_take, hlen]; omega),
          List.getElem_take]
      · rw [List.getElem_append]
        split_ifs with hlt_take
        · exfalso; simp [List.length_take, hlen] at hlt_take; omega
        · simp only [List.getElem_take]
          rw [hget_n i hi₁]
          congr 1
          rw [List.length_take_of_le (by omega), Nat.mod_eq_sub_mod hge,
            Nat.mod_eq_of_lt (by simp [List.length_take, hlen] at hi₂; omega)]
    have hT'sub : ∀ p ∈ T', ∃ u ∈ binaryCyclicHammingCode r α, p = List.ofFn u := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      have hcD : c ∈ D := (Finset.mem_filter.mp hc).1
      have hcT : c ∈ T := (Finset.mem_filter.mp hcD).1
      obtain ⟨v, hv, rfl⟩ := hTsub c hcT
      have hv_len : (List.ofFn v).length = n * 2 := List.length_ofFn
      have hcne : (List.ofFn v) ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨_, _, hget_n⟩ := (hasPeriod_iff_forall_getElem hcne).mp (hper_Dodd (List.ofFn v) hc)
      let u : Fin n → ZMod 2 := fun j ↦ (List.ofFn v)[j.1]'(by rw [hv_len]; omega)
      have hu_eq : (List.ofFn v).take n = List.ofFn u := by
        refine List.ext_getElem (by simp [hv_len]; omega) fun i hi₁ hi₂ ↦ ?_
        simp [u]
      have hu_mem : u ∈ binaryCyclicHammingCode r α := by
        rw [mem_binaryCyclicHammingCode_iff]
        have hv0 : deinterleaveSlice 2 v 0 ∈ binaryCyclicHammingCode r α := hv 0
        rw [mem_binaryCyclicHammingCode_iff] at hv0
        have hslice_eq : ∀ j : Fin n,
            deinterleaveSlice 2 v 0 j = u ⟨(2 * j.1) % n, Nat.mod_lt _ hn_pos⟩ := by
          intro j
          rw [deinterleaveSlice_apply]
          have h2j_lt : 2 * j.1 < n * 2 := by omega
          have hidx : (finProdFinEquiv (j, (0 : Fin 2)) : ℕ) = 2 * j.1 := by
            change 0 + 2 * j.1 = 2 * j.1; omega
          have hv_get : v (finProdFinEquiv (j, (0 : Fin 2))) =
              (List.ofFn v)[2 * j.1]'(by rw [hv_len]; exact h2j_lt) := by
            rw [List.getElem_ofFn]; congr 1; exact Fin.ext hidx
          rw [hv_get, hget_n (2 * j.1) (by rw [hv_len]; exact h2j_lt)]
        let φ := ZMod.castHom (dvd_refl 2) K
        have hsum_sq : ∀ (s : Finset (Fin n)) (g : Fin n → K),
            (∑ j ∈ s, g j) ^ 2 = ∑ j ∈ s, (g j) ^ 2 := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
            calc (g a + ∑ j ∈ s, g j) ^ 2
                = (g a) ^ 2 + (∑ j ∈ s, g j) ^ 2 + (2 : K) * g a * (∑ j ∈ s, g j) := by ring
              _ = (g a) ^ 2 + (∑ j ∈ s, g j) ^ 2 := by rw [h2]; ring
        have hsq : ∑ j : Fin n,
            φ (u ⟨(2 * j.1) % n, Nat.mod_lt _ hn_pos⟩) * (α : K) ^ ((2 * j.1) % n) = 0 := by
          have h0 : (∑ j : Fin n, φ (deinterleaveSlice 2 v 0 j) * (α : K) ^ (j : ℕ)) ^ 2 = 0 := by
            rw [hv0, zero_pow (by decide)]
          rw [hsum_sq] at h0
          rw [← h0]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hslice_eq j, mul_pow, ← pow_mul, mul_comm j.1 2]
          have hφ_sq : φ (u ⟨(2 * j.1) % n, Nat.mod_lt _ hn_pos⟩) ^ 2 =
              φ (u ⟨(2 * j.1) % n, Nat.mod_lt _ hn_pos⟩) := by
            set b := u ⟨(2 * j.1) % n, Nat.mod_lt _ hn_pos⟩
            rcases eq_or_ne b 0 with hb0 | hbne
            · rw [hb0, map_zero, zero_pow (by decide)]
            · have hb1 : b = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) b hbne
              rw [hb1, map_one, one_pow]
          have hpow_mod : (α : K) ^ (2 * j.1) = (α : K) ^ ((2 * j.1) % n) := by
            have hαn : (α : K) ^ n = 1 := Units.ext_iff.mp (hα ▸ pow_orderOf_eq_one α)
            have hdiv := Nat.div_add_mod (2 * j.1) n
            conv_lhs => rw [← hdiv, pow_add, pow_mul, hαn, one_pow, one_mul]
          rw [hφ_sq, hpow_mod]
        obtain ⟨m, hm⟩ := hn_odd
        let mul2Equiv : Fin n ≃ Fin n :=
          { toFun := fun j ↦ ⟨(2 * j.1) % n, Nat.mod_lt _ hn_pos⟩
            invFun := fun k ↦ ⟨((m + 1) * k.1) % n, Nat.mod_lt _ hn_pos⟩
            left_inv := fun j ↦ by
              ext; dsimp only
              have hmul : (m + 1) * (2 * j.1) = j.1 + j.1 * n := by
                calc (m + 1) * (2 * j.1) = j.1 + j.1 * (2 * m + 1) := by ring
                  _ = j.1 + j.1 * n := by rw [← hm]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmul,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
            right_inv := fun k ↦ by
              ext; dsimp only
              have hmul : 2 * ((m + 1) * k.1) = k.1 + k.1 * n := by
                calc 2 * ((m + 1) * k.1) = k.1 + k.1 * (2 * m + 1) := by ring
                  _ = k.1 + k.1 * n := by rw [← hm]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmul,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2] }
        rw [← mul2Equiv.sum_comp (fun k : Fin n ↦ φ (u k) * (α : K) ^ (k : ℕ))]
        exact hsq
      exact ⟨u, hu_mem, hu_eq⟩
    have hrot_Dodd : ∀ c₁ ∈ Dodd, ∀ c₂ ∈ Dodd,
        List.IsRotated (c₁.take n) (c₂.take n) → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ hrot
      have hc₁T : c₁ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1
      have hc₂T : c₂ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
      obtain ⟨k, hk, hrot_eq⟩ := List.isRotated_iff_mod.mp hrot
      set a := (c₁.take n).take k
      set b := (c₁.take n).drop k
      have ha : c₁.take n = a ++ b := (List.take_append_drop k (c₁.take n)).symm
      have hb : c₂.take n = b ++ a := hrot_eq ▸ List.rotate_eq_drop_append_take hk
      have hrot12 : List.IsRotated c₁ c₂ := by
        rw [hrep_Dodd c₁ hc₁, hrep_Dodd c₂ hc₂, ha, hb,
          show (a ++ b) ++ (a ++ b) = a ++ (b ++ a ++ b) by simp [List.append_assoc],
          show (b ++ a) ++ (b ++ a) = (b ++ a ++ b) ++ a by simp [List.append_assoc]]
        exact List.isRotated_append
      exact hTinj c₁ hc₁T c₂ hc₂T hrot12
    have hinj_Dodd : Set.InjOn (fun c ↦ c.take n) (Dodd : Set (List (ZMod 2))) :=
      fun c₁ hc₁ c₂ hc₂ (heq : c₁.take n = c₂.take n) ↦
        hrot_Dodd c₁ hc₁ c₂ hc₂ (heq ▸ List.IsRotated.refl _)
    have hT'inj : ∀ p₁ ∈ T', ∀ p₂ ∈ T', List.IsRotated p₁ p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hrot
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hp₂
      rw [hrot_Dodd c₁ hc₁ c₂ hc₂ hrot]
    have hT'len : ∀ p ∈ T', p.length = 2 ^ r - 1 := by
      intro p hp; obtain ⟨u, _, rfl⟩ := hT'sub p hp; simp
    have hT'_split : (T'.filter IsFullPeriod).card + (T'.filter IsDegenerated).card = T'.card := by
      have hneg : T'.filter (fun p ↦ ¬ IsFullPeriod p) = T'.filter IsDegenerated := by
        ext p; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hpT', hnf⟩ ↦ ⟨hpT', ?_⟩, fun ⟨hpT', hdeg⟩ ↦ ⟨hpT', fun hf ↦ hf.2 hdeg⟩⟩
        have hpne : p ≠ [] := List.ne_nil_of_length_pos (by rw [hT'len p hpT']; exact hn_pos)
        have hne : InformationTheory.minimalPeriod p ≠ p.length :=
          fun h ↦ hnf ((isFullPeriod_iff_minimalPeriod_eq hpne).mpr h)
        have hle : InformationTheory.minimalPeriod p ≤ p.length := minimalPeriod_le hpne
        exact (isDegenerated_iff_minimalPeriod_lt hpne).mpr (by omega)
      rw [← hneg]
      have hs := Finset.sum_filter_add_sum_filter_not T' IsFullPeriod (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
      exact hs
    have hT'full : (T'.filter IsFullPeriod).card ≤ 2 ^ (2 ^ r - 1 - r) / n :=
      (Nat.le_div_iff_mul_le hn_pos).mpr
        (card_fullPeriod_orbits_mul_le hr2 hcard hα T' hT'sub hT'inj)
    have hT'deg : (T'.filter IsDegenerated).card < 2 ^ (2 ^ (r - 1)) :=
      card_degenerated_orbits_lt hr2 T' hT'len
    have hDodd_eq : Dodd.card = T'.card := (Finset.card_image_of_injOn hinj_Dodd).symm
    omega
  have hmp_even : ∀ c ∈ Deven,
      3 * InformationTheory.minimalPeriod c ≤ 2 * n ∧ Even (InformationTheory.minimalPeriod c) := by
    intro c hc
    have hcD : c ∈ D := (Finset.mem_filter.mp hc).1
    have hnot_n : ¬ (InformationTheory.minimalPeriod c ∣ n) := (Finset.mem_filter.mp hc).2
    have hcT : c ∈ T := (Finset.mem_filter.mp hcD).1
    have hdeg : IsDegenerated c := (Finset.mem_filter.mp hcD).2
    have hlen : c.length = n * 2 := hc_len c hcT
    have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    set mp := InformationTheory.minimalPeriod c
    have hdvd_2n : mp ∣ 2 * n := by
      rw [mul_comm, ← hlen]; exact minimalPeriod_dvd hcne
    have hlt_2n : mp < 2 * n := by
      rw [mul_comm, ← hlen]; exact (isDegenerated_iff_minimalPeriod_lt hcne).mp hdeg
    have h2_dvd : 2 ∣ mp := by
      by_contra hnot2
      have hcop : Nat.Coprime mp 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2 |>.symm
      exact hnot_n (hcop.dvd_of_dvd_mul_left hdvd_2n)
    obtain ⟨d, hd_eq⟩ := h2_dvd
    have hd_dvd : d ∣ n :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hd_eq ▸ hdvd_2n)
    have hd_lt : d < n := by omega
    have hd_pos : 0 < d := by
      have hpos := minimalPeriod_pos hcne
      omega
    set q := n / d
    have hq_mul : d * q = n := Nat.mul_div_cancel' hd_dvd
    have hq_ne1 : q ≠ 1 := fun hq1 ↦ by rw [hq1, mul_one] at hq_mul; omega
    have hq_ne2 : q ≠ 2 := fun hq2 ↦ by
      obtain ⟨m, hm⟩ := hn_odd
      rw [hq2, mul_comm] at hq_mul
      omega
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq_mul; omega
    have hq_ge3 : 3 ≤ q := by omega
    have h3d : 3 * d ≤ n := by nlinarith
    exact ⟨by omega, ⟨d, by omega⟩⟩
  have hDeven_bound : ∀ (M : ℕ), (∀ c ∈ Deven, InformationTheory.minimalPeriod c < M) →
      Deven.card ≤ 2 ^ M - 1 := by
    intro M hM
    have himg_sub :
        Deven.image (fun c ↦ c.take (InformationTheory.minimalPeriod c)) ⊆
          doubleBinaryListsLt M := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      exact mem_doubleBinaryListsLt (lt_of_le_of_lt (List.length_take_le _ _) (hM c hc))
    have hinj :
        Set.InjOn (fun c ↦ c.take (InformationTheory.minimalPeriod c))
          (Deven : Set (List (ZMod 2))) := by
      intro c₁ hc₁ c₂ hc₂ hp_eq
      have hc₁T : c₁ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1
      have hc₂T : c₂ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1
      have hlen₁ : c₁.length = n * 2 := hc_len c₁ hc₁T
      have hlen₂ : c₂.length = n * 2 := hc_len c₂ hc₂T
      have hc₁ne : c₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hc₂ne : c₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hmp_eq :
          InformationTheory.minimalPeriod c₁ = InformationTheory.minimalPeriod c₂ := by
        have hl1 : (c₁.take (InformationTheory.minimalPeriod c₁)).length =
            InformationTheory.minimalPeriod c₁ :=
          List.length_take_of_le (minimalPeriod_le hc₁ne)
        have hl2 : (c₂.take (InformationTheory.minimalPeriod c₂)).length =
            InformationTheory.minimalPeriod c₂ :=
          List.length_take_of_le (minimalPeriod_le hc₂ne)
        exact hl1.symm.trans ((congrArg List.length hp_eq).trans hl2)
      obtain ⟨_, _, p₁, hp₁len, hrep₁⟩ := hasPeriod_minimalPeriod hc₁ne
      obtain ⟨_, _, p₂, hp₂len, hrep₂⟩ := hasPeriod_minimalPeriod hc₂ne
      have hrec : ∀ {c p : List (ZMod 2)} (hcne : c ≠ [])
          (hlen : p.length = InformationTheory.minimalPeriod c)
          (hrep : c =
            (List.replicate (c.length / InformationTheory.minimalPeriod c) p).flatten),
          p = c.take (InformationTheory.minimalPeriod c) := by
        intro c p hcne hlen hrep
        have hq_pos : 0 < c.length / InformationTheory.minimalPeriod c :=
          Nat.div_pos (minimalPeriod_le hcne) (minimalPeriod_pos hcne)
        cases hq : c.length / InformationTheory.minimalPeriod c with
        | zero => omega
        | succ k =>
          rw [← hlen]
          conv_rhs => rw [hrep, hq, List.replicate_succ, List.flatten_cons, List.take_left]
      have hp_eq' :
          c₁.take (InformationTheory.minimalPeriod c₁) =
            c₂.take (InformationTheory.minimalPeriod c₂) := hp_eq
      rw [hrep₁, hrep₂, hrec hc₁ne hp₁len hrep₁, hrec hc₂ne hp₂len hrep₂,
        hp_eq', hlen₁, hlen₂, hmp_eq]
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg_sub).trans (card_doubleBinaryListsLt M)
  change D.card ≤ 2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))
  rcases lt_or_ge r 5 with hr5 | hr5
  · interval_cases hr_val : r
    · have hn3 : n = 3 := by dsimp [n]; rw [hr_val]; norm_num
      have hDeven : Deven.card ≤ 2 ^ 3 - 1 := hDeven_bound 3 fun c hc ↦ by
        have h := (hmp_even c hc).1; rw [hn3] at h; omega
      rw [hn3] at hodd_bound; norm_num at hodd_bound ⊢; omega
    · have hn7 : n = 7 := by dsimp [n]; rw [hr_val]; norm_num
      have hDeven : Deven.card ≤ 2 ^ 5 - 1 := hDeven_bound 5 fun c hc ↦ by
        have h := (hmp_even c hc).1; rw [hn7] at h; omega
      rw [hn7] at hodd_bound; norm_num at hodd_bound ⊢; omega
    · have hn15 : n = 15 := by dsimp [n]; rw [hr_val]; norm_num
      let DevenLt10 := Deven.filter (fun c ↦ InformationTheory.minimalPeriod c < 10)
      let DevenEq10 := Deven.filter (fun c ↦ ¬ (InformationTheory.minimalPeriod c < 10))
      have hDeven_split : DevenLt10.card + DevenEq10.card = Deven.card := by
        have hs := Finset.sum_filter_add_sum_filter_not Deven
          (fun c ↦ InformationTheory.minimalPeriod c < 10) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
        exact hs
      have hLt10_le : DevenLt10.card ≤ 2 ^ 10 - 1 := by
        have himg_sub :
            DevenLt10.image (fun c ↦ c.take (InformationTheory.minimalPeriod c)) ⊆
              doubleBinaryListsLt 10 := by
          intro p hp
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
          have hlt : InformationTheory.minimalPeriod c < 10 := (Finset.mem_filter.mp hc).2
          exact mem_doubleBinaryListsLt (lt_of_le_of_lt (List.length_take_le _ _) hlt)
        have hinj :
            Set.InjOn (fun c ↦ c.take (InformationTheory.minimalPeriod c))
              (DevenLt10 : Set (List (ZMod 2))) := by
          intro c₁ hc₁ c₂ hc₂ hp_eq
          have hc₁E : c₁ ∈ Deven := (Finset.mem_filter.mp hc₁).1
          have hc₂E : c₂ ∈ Deven := (Finset.mem_filter.mp hc₂).1
          have hc₁T : c₁ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁E).1).1
          have hc₂T : c₂ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂E).1).1
          have hlen₁ : c₁.length = n * 2 := hc_len c₁ hc₁T
          have hlen₂ : c₂.length = n * 2 := hc_len c₂ hc₂T
          have hc₁ne : c₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hc₂ne : c₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hmp_eq :
              InformationTheory.minimalPeriod c₁ = InformationTheory.minimalPeriod c₂ := by
            have hl1 : (c₁.take (InformationTheory.minimalPeriod c₁)).length =
                InformationTheory.minimalPeriod c₁ :=
              List.length_take_of_le (minimalPeriod_le hc₁ne)
            have hl2 : (c₂.take (InformationTheory.minimalPeriod c₂)).length =
                InformationTheory.minimalPeriod c₂ :=
              List.length_take_of_le (minimalPeriod_le hc₂ne)
            exact hl1.symm.trans ((congrArg List.length hp_eq).trans hl2)
          obtain ⟨_, _, p₁, hp₁len, hrep₁⟩ := hasPeriod_minimalPeriod hc₁ne
          obtain ⟨_, _, p₂, hp₂len, hrep₂⟩ := hasPeriod_minimalPeriod hc₂ne
          have hrec : ∀ {c p : List (ZMod 2)} (hcne : c ≠ [])
              (hlen : p.length = InformationTheory.minimalPeriod c)
              (hrep : c =
                (List.replicate (c.length / InformationTheory.minimalPeriod c) p).flatten),
              p = c.take (InformationTheory.minimalPeriod c) := by
            intro c p hcne hlen hrep
            have hq_pos : 0 < c.length / InformationTheory.minimalPeriod c :=
              Nat.div_pos (minimalPeriod_le hcne) (minimalPeriod_pos hcne)
            cases hq : c.length / InformationTheory.minimalPeriod c with
            | zero => omega
            | succ k =>
              rw [← hlen]
              conv_rhs => rw [hrep, hq, List.replicate_succ, List.flatten_cons, List.take_left]
          have hp_eq' :
              c₁.take (InformationTheory.minimalPeriod c₁) =
                c₂.take (InformationTheory.minimalPeriod c₂) := hp_eq
          rw [hrep₁, hrep₂, hrec hc₁ne hp₁len hrep₁, hrec hc₂ne hp₂len hrep₂,
            hp_eq', hlen₁, hlen₂, hmp_eq]
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg_sub).trans (card_doubleBinaryListsLt 10)
      have hEq10_mp : ∀ c ∈ DevenEq10, InformationTheory.minimalPeriod c = 10 := by
        intro c hc
        have hcE : c ∈ Deven := (Finset.mem_filter.mp hc).1
        have hge10 : ¬ (InformationTheory.minimalPeriod c < 10) := (Finset.mem_filter.mp hc).2
        obtain ⟨h3mp, ⟨d, hd⟩⟩ := hmp_even c hcE
        rw [hn15] at h3mp
        omega
      have hEq10_rep : ∀ c ∈ DevenEq10, c = c.take 10 ++ c.take 10 ++ c.take 10 := by
        intro c hc
        have hcE : c ∈ Deven := (Finset.mem_filter.mp hc).1
        have hcT : c ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hcE).1).1
        have hlen : c.length = 30 := by rw [hc_len c hcT, hn15]
        have hcne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hmp10 : InformationTheory.minimalPeriod c = 10 := hEq10_mp c hc
        obtain ⟨_, _, p, hplen, hrep⟩ := hasPeriod_minimalPeriod hcne
        rw [hmp10] at hplen hrep
        rw [hlen] at hrep
        have hrep' : c = (List.replicate 3 p).flatten := by
          simpa [show 30 / 10 = 3 by norm_num] using hrep
        have hp_eq : p = c.take 10 := by
          rw [← hplen]
          calc p = (List.replicate 3 p).flatten.take p.length := by simp [List.replicate_succ]
            _ = c.take p.length := by rw [← hrep']
        calc c = (List.replicate 3 p).flatten := hrep'
          _ = p ++ (p ++ p) := by simp [List.replicate_succ]
          _ = c.take 10 ++ c.take 10 ++ c.take 10 := by rw [hp_eq, List.append_assoc]
      let ψ : DevenEq10 × Bool → (Fin 10 → ZMod 2) := fun ⟨⟨c, hc⟩, b⟩ i ↦
        have hcT : c ∈ T :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1
        have hlen : c.length = 30 := by rw [hc_len c hcT, hn15]
        if b then c[(i.1 + 1) % 10]'(by omega) else c[i.1]'(by omega)
      have hψ_inj : Function.Injective ψ := by
        have hrot_eq : ∀ (c₁ c₂ : List (ZMod 2)) (hc₁ : c₁ ∈ DevenEq10) (hc₂ : c₂ ∈ DevenEq10)
            (hstep : ∀ i : Fin 10,
              c₁[i.1]'(by
                have hc₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp
                  (Finset.mem_filter.mp hc₁).1).1).1
                rw [hc_len c₁ hc₁T, hn15]; omega) =
              c₂[(i.1 + 1) % 10]'(by
                have hc₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp
                  (Finset.mem_filter.mp hc₂).1).1).1
                rw [hc_len c₂ hc₂T, hn15]; omega)),
            False := by
          intro c₁ c₂ hc₁ hc₂ hstep
          have hc₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hc₁).1).1).1
          have hc₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hc₂).1).1).1
          have hlen₁ : c₁.length = 30 := by rw [hc_len c₁ hc₁T, hn15]
          have hlen₂ : c₂.length = 30 := by rw [hc_len c₂ hc₂T, hn15]
          have hc₁ne : c₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
          have htake_rot : c₂.take 10 = (c₂.take 10).take 1 ++ (c₂.take 10).drop 1 :=
            (List.take_append_drop 1 (c₂.take 10)).symm
          have htake12 : c₁.take 10 = (c₂.take 10).drop 1 ++ (c₂.take 10).take 1 := by
            refine List.ext_getElem (by simp [List.length_take, hlen₁, hlen₂]) fun i hi₁ hi₂ ↦ ?_
            have hi10 : i < 10 := by simp [List.length_take, hlen₁] at hi₁; omega
            have hlen_d : ((c₂.take 10).drop 1).length = 9 := by simp [List.length_take, hlen₂]
            rw [List.getElem_take, hstep ⟨i, hi10⟩]
            rcases lt_or_ge i 9 with hi9 | hi9
            · rw [List.getElem_append_left (by omega), List.getElem_drop, List.getElem_take]
              congr 1
              simp only [Nat.mod_eq_of_lt (by omega : i + 1 < 10)]
              omega
            · have hi9' : i = 9 := by omega
              subst hi9'
              have hle1 : ((c₂.take 10).drop 1).length ≤ 9 := by omega
              rw [List.getElem_append_right hle1]
              simp only [List.getElem_take]
              congr 1
              rw [hlen_d]
          set u := (c₂.take 10).take 1
          set v := (c₂.take 10).drop 1
          have hrot12 : List.IsRotated c₁ c₂ := by
            rw [hEq10_rep c₁ hc₁, hEq10_rep c₂ hc₂, htake12, htake_rot,
              show (v ++ u) ++ (v ++ u) ++ (v ++ u) = v ++ (u ++ v ++ u ++ v ++ u) by
                simp [List.append_assoc],
              show (u ++ v) ++ (u ++ v) ++ (u ++ v) = (u ++ v ++ u ++ v ++ u) ++ v by
                simp [List.append_assoc]]
            exact List.isRotated_append
          have hc12 : c₁ = c₂ := hTinj c₁ hc₁T c₂ hc₂T hrot12
          subst hc12
          have hper1 : HasPeriod c₁ 1 := by
            rw [hasPeriod_iff_forall_getElem hc₁ne]
            refine ⟨by decide, by simp, fun i hi ↦ ?_⟩
            have hper10 : HasPeriod c₁ 10 := by
              rw [← hEq10_mp c₁ hc₁]; exact hasPeriod_minimalPeriod hc₁ne
            obtain ⟨_, _, hget10⟩ := (hasPeriod_iff_forall_getElem hc₁ne).mp hper10
            have h1 : ∀ k : ℕ, c₁[k % 10]'(by omega) = c₁[(k + 1) % 10]'(by omega) := fun k ↦ by
              have hs := hstep ⟨k % 10, Nat.mod_lt k (by decide)⟩
              simpa [Nat.mod_add_mod] using hs
            have hind : ∀ k : ℕ, c₁[k % 10]'(by omega) = c₁[0]'(by omega) := by
              intro k; induction k with
              | zero => simp
              | succ m ih => rw [← h1 m, ih]
            rw [hget10 i hi, hind i]
            congr 1
            simp only [Nat.mod_one]
          have hle1 : InformationTheory.minimalPeriod c₁ ≤ 1 :=
            minimalPeriod_le_of_hasPeriod hc₁ne hper1
          have hmp10 := hEq10_mp c₁ hc₁
          omega
        intro ⟨⟨c₁, hc₁⟩, b₁⟩ ⟨⟨c₂, hc₂⟩, b₂⟩ heq
        have hc₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hc₁).1).1).1
        have hc₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hc₂).1).1).1
        have hlen₁ : c₁.length = 30 := by rw [hc_len c₁ hc₁T, hn15]
        have hlen₂ : c₂.length = 30 := by rw [hc_len c₂ hc₂T, hn15]
        cases b₁ <;> cases b₂
        · have htake_eq : c₁.take 10 = c₂.take 10 := by
            refine List.ext_getElem (by simp [List.length_take, hlen₁, hlen₂]) fun i hi₁ hi₂ ↦ ?_
            have hi10 : i < 10 := by simp [List.length_take, hlen₁] at hi₁; omega
            have h := congrFun heq ⟨i, hi10⟩
            simpa [ψ] using h
          have hc12 : c₁ = c₂ := by rw [hEq10_rep c₁ hc₁, hEq10_rep c₂ hc₂, htake_eq]
          subst hc12; rfl
        · exfalso; refine hrot_eq c₁ c₂ hc₁ hc₂ fun i ↦ ?_
          have h := congrFun heq i; simpa [ψ] using h
        · exfalso; refine hrot_eq c₂ c₁ hc₂ hc₁ fun i ↦ ?_
          have h := congrFun heq i; simpa [ψ] using h.symm
        · have htake_eq : c₁.take 10 = c₂.take 10 := by
            refine List.ext_getElem (by simp [List.length_take, hlen₁, hlen₂]) fun i hi₁ hi₂ ↦ ?_
            have hi10 : i < 10 := by simp [List.length_take, hlen₁] at hi₁; omega
            have h := congrFun heq ⟨(i + 9) % 10, Nat.mod_lt _ (by decide)⟩
            have hmod : (((i + 9) % 10) + 1) % 10 = i := by
              rw [Nat.mod_add_mod, show i + 9 + 1 = i + 10 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi10]
            simpa [ψ, hmod] using h
          have hc12 : c₁ = c₂ := by rw [hEq10_rep c₁ hc₁, hEq10_rep c₂ hc₂, htake_eq]
          subst hc12; rfl
      have hEq10_le : DevenEq10.card * 2 ≤ 2 ^ 10 := by
        have hcard := Fintype.card_le_of_injective ψ hψ_inj
        simpa [Fintype.card_prod, ZMod.card] using hcard
      rw [hn15] at hodd_bound; norm_num at hodd_bound ⊢; omega
  · have hlin_pow : ∀ k : ℕ, 5 ≤ k → 6 * k ≤ 2 ^ k + 5 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hm32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        rw [pow_succ']; omega
    have h6r := hlin_pow r hr5
    have hDeven : Deven.card ≤ 2 ^ (2 ^ r - 2 * r + 2) - 1 :=
      hDeven_bound (2 ^ r - 2 * r + 2) fun c hc ↦ by
        have h := (hmp_even c hc).1
        omega
    have hdiv_le : 2 ^ (2 ^ r - 1 - r) / n ≤ 2 ^ (2 ^ r - 2 * r + 2) := by
      apply Nat.div_le_of_le_mul
      have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h1_r : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
      have h2r_16 : 2 ^ 4 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hexp_le : 2 ^ r - 1 - r ≤ (2 ^ r - 2 * r + 2) + (r - 1) := by omega
      calc 2 ^ (2 ^ r - 1 - r)
          ≤ 2 ^ ((2 ^ r - 2 * r + 2) + (r - 1)) := Nat.pow_le_pow_right (by decide) hexp_le
        _ = 2 ^ (2 ^ r - 2 * r + 2) * 2 ^ (r - 1) := pow_add _ _ _
        _ ≤ 2 ^ (2 ^ r - 2 * r + 2) * n := Nat.mul_le_mul_left _ (by omega)
        _ = n * 2 ^ (2 ^ r - 2 * r + 2) := mul_comm _ _
    have hpow_dbl :
        2 ^ (2 ^ r - 2 * r + 2) + 2 ^ (2 ^ r - 2 * r + 2) = 2 ^ (2 ^ r - 2 * r + 3) := by
      rw [← two_mul, ← pow_succ']
    have hpos_a : 1 ≤ 2 ^ (2 ^ r - 2 * r + 2) := Nat.one_le_pow _ _ (by decide)
    have hpos_b : 1 ≤ 2 ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
    change D.card ≤ 2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))
    omega

end DoubleBinaryHammingOrbits

end Papers.arxiv_2607_14840
