module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Alesandroni, Christopher Chin, and Noah Ripke, "Characterizing Steiner systems via
Betti numbers of monomial ideals", arXiv:2609.31783v1 (arXiv:2609.31783v1),
https://arxiv.org/abs/2609.31783v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_31783.SQS

/-!
# Characterization of General Steiner Systems via Shadow Ideals

Complete formalization of Section 5 (*Characterization of `S(t, k, n)`*) of Guillermo Alesandroni,
Christopher Chin, and Noah Ripke, *Characterizing Steiner systems via Betti numbers of monomial
ideals* (`arXiv:2609.31783`).

Building on the `(t - 1)`-shadow design, `(t - 1)`-shadow ideal, and general `(t, k)`
double-counting infrastructure from `Defs.lean` and `SQS.lean`, we establish:
1. Existence of a private `(t - 1)`-block inside `m ∈ B` whenever `2 ≤ t < k`,
   `shadowDesign (t - 1) B` is `(k.choose (t - 1) - t + 1)`-cover-free, and a distinct block
   `m' ∈ B` satisfies `t ≤ #(m ∩ m')` (`Papers.arxiv_2609_31783.lemma6'_of_lt`,
   `Papers.arxiv_2609_31783.lemma6'`).
2. The general extremal bound `k.choose t * #B ≤ n.choose t` and equality characterization of
   `S(t, k, n)` for `k`-uniform families `B` on `Fin n` with `2 ≤ t < k`,
   `k + t * (k.choose t - k + t - 1) < n`, and `(k.choose (t - 1) - t + 1)`-cover-free
   `(t - 1)`-shadow design (`Papers.arxiv_2609_31783.theorem7'`,
   `Papers.arxiv_2609_31783.theorem7'_div`, `Papers.arxiv_2609_31783.theorem7'_rat`).
3. The bidirectional total Betti number characterization of general Steiner systems `S(t, k, n)`
   via the `(t - 1)`-shadow ideal `shadowIdeal K (t - 1) B` in homological degrees
   `0 ≤ i ≤ k.choose (t - 1) - 1` (`Papers.arxiv_2609_31783.corollary8'`,
   `Papers.arxiv_2609_31783.corollary8'_mul`, `Papers.arxiv_2609_31783.corollary8'_rat`).
4. Concrete `S(3, 4, 16)` (`AG(4, 2)`) witness (`Papers.arxiv_2609_31783.witness_ag42_corollary8'`)
   satisfying the general threshold `4 + 3 * (4.choose 3 - 4 + 3 - 1) = 10 < 16`, together with
   sharpness counterexamples at `t = 1` showing why `2 ≤ t` cannot be omitted in the general
   characterization (`Papers.arxiv_2609_31783.witness_t_one_sharpness_theorem7'`,
   `Papers.arxiv_2609_31783.witness_t_one_sharpness_corollary8'`).

## Main declarations

* `Papers.arxiv_2609_31783.lemma6'_of_lt`, `Papers.arxiv_2609_31783.lemma6'`: existence of a
  private `(t - 1)`-subset when `shadowDesign (t - 1) B` is `(k.choose (t - 1) - t + 1)`-cover-free
  and two distinct `k`-blocks intersect in at least `t` points.
* `Papers.arxiv_2609_31783.theorem7'`, `Papers.arxiv_2609_31783.theorem7'_div`,
  `Papers.arxiv_2609_31783.theorem7'_rat`: general extremal bound `k.choose t * #B ≤ n.choose t`
  and equality characterization of `S(t, k, n)` for `2 ≤ t < k` and
  `k + t * (k.choose t - k + t - 1) < n`.
* `Papers.arxiv_2609_31783.corollary8'`, `Papers.arxiv_2609_31783.corollary8'_mul`,
  `Papers.arxiv_2609_31783.corollary8'_rat`: bidirectional total Betti number characterizations of
  `S(t, k, n)` via `shadowIdeal K (t - 1) B`.
* `Papers.arxiv_2609_31783.witness_ag42_corollary8'`,
  `Papers.arxiv_2609_31783.witness_t_one_sharpness_theorem7'`,
  `Papers.arxiv_2609_31783.witness_t_one_sharpness_corollary8'`: `AG(4, 2)` witness and `t = 1`
  boundary sharpness counterexamples.

## Source correspondence

* `main.tex`:
  - Section 5, `\label{Lemma 6'}` (lines 430–446): `Papers.arxiv_2609_31783.lemma6'_of_lt`,
    `Papers.arxiv_2609_31783.lemma6'`.
  - Section 5, `\label{Th 7'}` (lines 448–479): `Papers.arxiv_2609_31783.theorem7'`,
    `Papers.arxiv_2609_31783.theorem7'_div`, `Papers.arxiv_2609_31783.theorem7'_rat`.
  - Section 5, `\label{Cor 8'}` (lines 481–487): `Papers.arxiv_2609_31783.corollary8'`,
    `Papers.arxiv_2609_31783.corollary8'_mul`, `Papers.arxiv_2609_31783.corollary8'_rat`,
    `Papers.arxiv_2609_31783.witness_ag42_corollary8'`,
    `Papers.arxiv_2609_31783.witness_t_one_sharpness_theorem7'`,
    `Papers.arxiv_2609_31783.witness_t_one_sharpness_corollary8'`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31783

/-! ### 1. Private `(t - 1)`-blocks under `(k.choose (t - 1) - t + 1)`-cover-freeness -/

section Lemma6'

private lemma nat_choose_le_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab with
  | refl => rfl
  | @step m _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma nat_choose_pred_ge {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    t ≤ k.choose (t - 1) := by
  have h1 : 1 ≤ t - 1 := by omega
  have hcle : k ≤ k.choose (t - 1) := by
    calc
      k = k.choose 1 := (Nat.choose_one_right k).symm
      _ ≤ k.choose (t - 1) := by
        rcases le_or_gt (t - 1) (k / 2) with hlow | hhigh
        · exact nat_choose_le_of_le_half h1 hlow
        · have hsymm : k.choose (t - 1) = k.choose (k - (t - 1)) :=
            (Nat.choose_symm (by omega)).symm
          rw [hsymm]
          exact nat_choose_le_of_le_half (by omega) (by omega)
  omega

/-- General-carrier version of `SteinerBetti.lemma6'`: for `2 ≤ t < k` and a `k`-uniform family `B`
on `V` whose `(t - 1)`-shadow design `shadowDesign (t - 1) B` is
`(k.choose (t - 1) - t + 1)`-cover-free, if `m, m' ∈ B` are distinct and intersect in at least `t`
points, then `m` contains a private `(t - 1)`-subset `e ⊆ m`. -/
theorem lemma6'_of_lt {V : Type*} [DecidableEq V] {t k : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htk : t < k) (hk : ∀ b ∈ B, #b = k)
    (hcf : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - t + 1))
    {m m' : Finset V} (hm : m ∈ B) (hm' : m' ∈ B) (hne : m ≠ m') (hinter : t ≤ #(m ∩ m')) :
    ∃ e ⊆ m, #e = t - 1 ∧ IsPrivate B e := by
  classical
  by_contra hno
  push Not at hno
  let I : Finset (Finset V) := (m ∩ m').powersetCard (t - 1)
  have hI_sub : I ⊆ m.powersetCard (t - 1) := Finset.powersetCard_mono Finset.inter_subset_left
  have hI_ge : t ≤ #I := by
    rw [Finset.card_powersetCard]
    calc
      t = t.choose (t - 1) := by rw [Nat.choose_symm (by omega), Nat.choose_one_right]
      _ ≤ (#(m ∩ m')).choose (t - 1) := Nat.choose_le_choose (t - 1) hinter
  let D : Finset (Finset V) := m.powersetCard (t - 1) \ I
  have hm_card : #(m.powersetCard (t - 1)) = k.choose (t - 1) := by
    rw [Finset.card_powersetCard, hk m hm]
  have hD_card : #D ≤ k.choose (t - 1) - t := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI_sub, hm_card]
    omega
  have hex_other : ∀ e ∈ D, ∃ l ∈ B, l ≠ m ∧ e ⊆ l := fun e he ↦ by
    have hem : e ∈ m.powersetCard (t - 1) := (Finset.mem_sdiff.mp he).1
    obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp hem
    exact exists_mem_ne_of_isPublic
      (isPublic_of_mem_of_not_isPrivate hm he_sub (hno e he_sub he_card)) m
  let otherBlock : Finset V → Finset V :=
    fun e ↦ if h : ∃ l ∈ B, l ≠ m ∧ e ⊆ l then h.choose else m
  have hother : ∀ e ∈ D, otherBlock e ∈ B ∧ otherBlock e ≠ m ∧ e ⊆ otherBlock e := fun e he ↦ by
    dsimp only [otherBlock]
    split_ifs with h
    · exact h.choose_spec
    · exact False.elim (h (hex_other e he))
  let ℬ : Finset (Finset (Finset V)) :=
    insert (m'.powersetCard (t - 1)) (D.image fun e ↦ (otherBlock e).powersetCard (t - 1))
  have hℬ_card : #ℬ ≤ k.choose (t - 1) - t + 1 := by
    calc
      #ℬ ≤ #(D.image fun e ↦ (otherBlock e).powersetCard (t - 1)) + 1 := Finset.card_insert_le _ _
      _ ≤ #D + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (k.choose (t - 1) - t) + 1 := Nat.add_le_add_right hD_card 1
  have hℬ_mem : ∀ Y ∈ ℬ, Y ∈ shadowDesign (t - 1) B ∧ Y ≠ m.powersetCard (t - 1) := by
    intro Y hY
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · refine ⟨powersetCard_mem_shadowDesign (t - 1) hm', fun heq ↦ hne.symm ?_⟩
      exact powersetCard_injective_of_le (by omega)
        (by rw [hk m' hm']; omega) (by rw [hk m hm]; omega) heq
    · obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hY'
      obtain ⟨hlB, hl_ne, _⟩ := hother e heD
      refine ⟨powersetCard_mem_shadowDesign (t - 1) hlB, fun heq ↦ hl_ne ?_⟩
      exact powersetCard_injective_of_le (by omega)
        (by rw [hk _ hlB]; omega) (by rw [hk m hm]; omega) heq
  obtain ⟨S, hSm, hS_not⟩ :=
    (Finset.isCoverFree_def (k.choose (t - 1) - t + 1) (shadowDesign (t - 1) B)).mp hcf |>.2
      (m.powersetCard (t - 1)) (powersetCard_mem_shadowDesign (t - 1) hm) ℬ hℬ_mem hℬ_card
  obtain ⟨hS_sub_m, hS_card⟩ := Finset.mem_powersetCard.mp hSm
  by_cases hS_sub_m' : S ⊆ m'
  · exact hS_not (m'.powersetCard (t - 1)) (Finset.mem_insert_self _ _)
      (Finset.mem_powersetCard.mpr ⟨hS_sub_m', hS_card⟩)
  · have hS_not_I : S ∉ I := fun hSI ↦
      hS_sub_m' ((Finset.mem_powersetCard.mp hSI).1.trans Finset.inter_subset_right)
    have hS_D : S ∈ D := Finset.mem_sdiff.mpr ⟨hSm, hS_not_I⟩
    have hmemℬ : (otherBlock S).powersetCard (t - 1) ∈ ℬ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS_D)
    exact hS_not _ hmemℬ (Finset.mem_powersetCard.mpr ⟨(hother S hS_D).2.2, hS_card⟩)

/-- For `2 ≤ t < k` and a `k`-uniform family `B` on `Fin n` whose `(t - 1)`-shadow design
`shadowDesign (t - 1) B` is `(k.choose (t - 1) - t + 1)`-cover-free, if `m, m' ∈ B` are distinct
and share at least `t` points, then `m` contains a private `(t - 1)`-block. -/
theorem lemma6' {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hk : ∀ b ∈ B, #b = k)
    (hcf : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - t + 1))
    {m m' : Finset (Fin n)} (hm : m ∈ B) (hm' : m' ∈ B) (hne : m ≠ m') (hinter : t ≤ #(m ∩ m')) :
    ∃ e ⊆ m, #e = t - 1 ∧ IsPrivate B e :=
  lemma6'_of_lt ht htk hk hcf hm hm' hne hinter

end Lemma6'

/-! ### 2. Extremal bound and Steiner characterization for `S(t, k, n)` -/

section Theorem7'AndCorollary8'

private lemma nat_le_choose {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    k ≤ k.choose t := by
  rcases le_or_gt t (k / 2) with hlow | hhigh
  · calc
      k = k.choose 1 := (Nat.choose_one_right k).symm
      _ ≤ k.choose t := nat_choose_le_of_le_half (by omega) hlow
  · have hsymm : k.choose t = k.choose (k - t) := (Nat.choose_symm htk.le).symm
    rw [hsymm]
    calc
      k = k.choose 1 := (Nat.choose_one_right k).symm
      _ ≤ k.choose (k - t) := nat_choose_le_of_le_half (by omega) (by omega)

/-- For `2 ≤ t < k` and `k + t * (k.choose t - k + t - 1) < n`, any `k`-uniform family `B` on
`Fin n` whose `(t - 1)`-shadow design `shadowDesign (t - 1) B` is
`(k.choose (t - 1) - t + 1)`-cover-free satisfies `k.choose t * #B ≤ n.choose t`, with equality
`k.choose t * #B = n.choose t` if and only if `B` is a Steiner system `S(t, k, n)`. -/
theorem theorem7' {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - k + t - 1) < n)
    (hk : ∀ b ∈ B, #b = k)
    (hcf : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - t + 1)) :
    k.choose t * #B ≤ n.choose t ∧ (k.choose t * #B = n.choose t ↔ IsSteinerSystem t k B) := by
  have hk_le_ct : k ≤ k.choose t := nat_le_choose ht htk
  have hk_ge_t : t ≤ k := htk.le
  have hsub_add : k.choose t - k + t = k.choose t - (k - t) := by
    zify [hk_ge_t, hk_le_ct, show k - t ≤ k.choose t from by omega]
    ring
  have hC_eq : k.choose t - (k - t + 1) = k.choose t - k + t - 1 := by
    rw [hsub_add, Nat.sub_add_eq]
  have hn' : k + t * (k.choose t - (k - t + 1)) < n := hC_eq.symm ▸ hn
  have hpriv_hit : ∀ m ∈ B, ∀ m' ∈ B, m ≠ m' → t ≤ #(m ∩ m') →
      ∃ e ∈ m.powersetCard (t - 1), IsPrivate B e := fun m hm m' hm' hne hinter ↦ by
    obtain ⟨e, he_sub, he_card, he_priv⟩ := lemma6'_of_lt ht htk hk hcf hm hm' hne hinter
    exact ⟨e, Finset.mem_powersetCard.mpr ⟨he_sub, he_card⟩, he_priv⟩
  have hbound := steinerBound_of_private_excess_uncovered ht htk hn' hk hpriv_hit
  refine ⟨hbound.1, ⟨hbound.2, fun hS ↦ ?_⟩⟩
  rw [Nat.mul_comm]
  exact hS.card_mul_choose

/-- Natural-division form of `SteinerBetti.theorem7'` (with exact-divisibility guard on the
equality characterization). -/
theorem theorem7'_div {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - k + t - 1) < n)
    (hk : ∀ b ∈ B, #b = k)
    (hcf : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - t + 1)) :
    #B ≤ n.choose t / k.choose t ∧
      (k.choose t ∣ n.choose t → (#B = n.choose t / k.choose t ↔ IsSteinerSystem t k B)) := by
  obtain ⟨hle, heq_iff⟩ := theorem7' ht htk hn hk hcf
  have hpos : 0 < k.choose t := Nat.choose_pos htk.le
  refine ⟨(Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm]), fun hdvd ↦ ?_⟩
  rw [← heq_iff]
  refine ⟨fun hdiv ↦ ?_, fun hmul ↦ ?_⟩
  · rw [hdiv, Nat.mul_div_cancel' hdvd]
  · rw [← hmul, Nat.mul_div_cancel_left _ hpos]

/-- Rational-division form of `SteinerBetti.theorem7'`. -/
theorem theorem7'_rat {n t k : ℕ} {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - k + t - 1) < n)
    (hk : ∀ b ∈ B, #b = k)
    (hcf : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - t + 1)) :
    (#B : ℚ) ≤ (n.choose t : ℚ) / (k.choose t : ℚ) ∧
      ((#B : ℚ) = (n.choose t : ℚ) / (k.choose t : ℚ) ↔ IsSteinerSystem t k B) := by
  obtain ⟨hle, heq_iff⟩ := theorem7' ht htk hn hk hcf
  have hpos_nat : 0 < k.choose t := Nat.choose_pos htk.le
  have hpos_rat : (0 : ℚ) < (k.choose t : ℚ) := Nat.cast_pos.mpr hpos_nat
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos_rat]
    have hcast : ((k.choose t * #B : ℕ) : ℚ) ≤ (n.choose t : ℚ) := Nat.cast_le.mpr hle
    linarith [show ((k.choose t * #B : ℕ) : ℚ) = (#B : ℚ) * (k.choose t : ℚ) by
      push_cast; ring]
  · rw [← heq_iff]
    constructor
    · intro hrat
      have hmul_q : (#B : ℚ) * (k.choose t : ℚ) = (n.choose t : ℚ) :=
        (div_eq_iff hpos_rat.ne').mp hrat.symm |>.symm
      apply Nat.cast_injective (R := ℚ)
      push_cast
      linarith
    · intro hmul
      rw [eq_div_iff hpos_rat.ne']
      have hcast : ((k.choose t * #B : ℕ) : ℚ) = (n.choose t : ℚ) := by exact_mod_cast hmul
      linarith [show ((k.choose t * #B : ℕ) : ℚ) = (#B : ℚ) * (k.choose t : ℚ) by
        push_cast; ring]

/-- Total Betti number characterization of general Steiner systems `S(t, k, n)` for `2 ≤ t < k`
and `k + t * (k.choose t - k + t - 1) < n`: a `k`-uniform family `B` on `Fin n` is an `S(t, k, n)`
if and only if `k.choose t ∣ n.choose t` and for every `i ≤ k.choose (t - 1) - 1`,
`bettiNumber K (shadowIdeal K (t - 1) B) i = (n.choose t / k.choose t).choose i`. -/
theorem corollary8' {n t k : ℕ} {K : Type*} [Field K] {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - k + t - 1) < n)
    (hk : ∀ b ∈ B, #b = k) :
    IsSteinerSystem t k B ↔
      k.choose t ∣ n.choose t ∧
        ∀ i ≤ k.choose (t - 1) - 1,
          bettiNumber K (shadowIdeal K (t - 1) B) i = (n.choose t / k.choose t).choose i := by
  constructor
  · intro hS
    exact proposition2' hS ht htk (by omega)
  · rintro ⟨hdvd, hbetti⟩
    have ht_le_ct : t ≤ k.choose (t - 1) := nat_choose_pred_ge ht htk
    have hone_le : 1 ≤ k.choose (t - 1) - 1 := by
      have h2_le : 2 ≤ k.choose (t - 1) := ht.trans ht_le_ct
      omega
    have hb1 : bettiNumber K (shadowIdeal K (t - 1) B) 1 = #B :=
      bettiNumber_shadowIdeal_one K ht htk.le hk
    have hp_eq : #B = n.choose t / k.choose t := by
      have h1 := hbetti 1 hone_le
      rw [hb1, Nat.choose_one_right] at h1
      exact h1
    have hmul : k.choose t * #B = n.choose t := by
      rw [hp_eq, Nat.mul_div_cancel' hdvd]
    have hcf_top : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - 1) := by
      refine (lemma5_shadowIdeal_forall (K := K) ht htk.le hk (k.choose (t - 1) - 1)).mpr ?_
      intro i hi
      rw [hp_eq]
      exact hbetti i hi
    have hmono_r : k.choose (t - 1) - t + 1 ≤ k.choose (t - 1) - 1 := by omega
    have hcf : (shadowDesign (t - 1) B).IsCoverFree (k.choose (t - 1) - t + 1) :=
      hcf_top.mono_left hmono_r
    exact (theorem7' ht htk hn hk hcf).2.mp hmul

/-- Division-free multiplicative form of `SteinerBetti.corollary8'`: for `2 ≤ t < k`,
`k + t * (k.choose t - k + t - 1) < n`, and `k`-uniform `B` on `Fin n`, `B` is an `S(t, k, n)` iff
`k.choose t * b₁(S / M_B^{(t - 1)}) = n.choose t` and
`b_i(S / M_B^{(t - 1)}) = (b₁(S / M_B^{(t - 1)})).choose i` for all `i ≤ k.choose (t - 1) - 1`. -/
theorem corollary8'_mul {n t k : ℕ} {K : Type*} [Field K] {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - k + t - 1) < n)
    (hk : ∀ b ∈ B, #b = k) :
    IsSteinerSystem t k B ↔
      k.choose t * bettiNumber K (shadowIdeal K (t - 1) B) 1 = n.choose t ∧
        ∀ i ≤ k.choose (t - 1) - 1,
          bettiNumber K (shadowIdeal K (t - 1) B) i =
            (bettiNumber K (shadowIdeal K (t - 1) B) 1).choose i := by
  rw [corollary8' (K := K) ht htk hn hk]
  have hpos : 0 < k.choose t := Nat.choose_pos htk.le
  have ht_le_ct : t ≤ k.choose (t - 1) := nat_choose_pred_ge ht htk
  have hone_le : 1 ≤ k.choose (t - 1) - 1 := by omega
  constructor
  · rintro ⟨hdvd, hbetti⟩
    have hb1 : bettiNumber K (shadowIdeal K (t - 1) B) 1 = n.choose t / k.choose t := by
      simpa using hbetti 1 hone_le
    refine ⟨by rw [hb1, Nat.mul_div_cancel' hdvd], fun i hi ↦ ?_⟩
    rw [hb1]
    exact hbetti i hi
  · rintro ⟨hmul, hbetti⟩
    have hdvd : k.choose t ∣ n.choose t :=
      ⟨bettiNumber K (shadowIdeal K (t - 1) B) 1, hmul.symm⟩
    have hb1 : bettiNumber K (shadowIdeal K (t - 1) B) 1 = n.choose t / k.choose t := by
      rw [← hmul, Nat.mul_div_cancel_left _ hpos]
    refine ⟨hdvd, fun i hi ↦ ?_⟩
    rw [← hb1]
    exact hbetti i hi

/-- Rational-division form of `SteinerBetti.corollary8'`. -/
theorem corollary8'_rat {n t k : ℕ} {K : Type*} [Field K] {B : Finset (Finset (Fin n))}
    (ht : 2 ≤ t) (htk : t < k) (hn : k + t * (k.choose t - k + t - 1) < n)
    (hk : ∀ b ∈ B, #b = k) :
    IsSteinerSystem t k B ↔
      (bettiNumber K (shadowIdeal K (t - 1) B) 1 : ℚ) = (n.choose t : ℚ) / (k.choose t : ℚ) ∧
        ∀ i ≤ k.choose (t - 1) - 1,
          bettiNumber K (shadowIdeal K (t - 1) B) i =
            (bettiNumber K (shadowIdeal K (t - 1) B) 1).choose i := by
  rw [corollary8'_mul (K := K) ht htk hn hk]
  refine and_congr_left fun _ ↦ ?_
  have hpos_rat : (0 : ℚ) < (k.choose t : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
  set b₁ := bettiNumber K (shadowIdeal K (t - 1) B) 1
  constructor
  · intro hmul
    rw [eq_div_iff hpos_rat.ne']
    have hcast : ((k.choose t * b₁ : ℕ) : ℚ) = (n.choose t : ℚ) := by exact_mod_cast hmul
    linarith [show ((k.choose t * b₁ : ℕ) : ℚ) = (b₁ : ℚ) * (k.choose t : ℚ) by push_cast; ring]
  · intro hrat
    have hmul_q : (b₁ : ℚ) * (k.choose t : ℚ) = (n.choose t : ℚ) :=
      (div_eq_iff hpos_rat.ne').mp hrat.symm |>.symm
    apply Nat.cast_injective (R := ℚ)
    push_cast
    linarith

end Theorem7'AndCorollary8'

/-! ### 3. Intended-domain `AG(4, 2)` witness and `t = 1` sharpness -/

section WitnessesAndSharpness

/-- Concrete non-degenerate `S(3, 4, 16)` (`AG(4, 2)`) witness verifying that the threshold
`4 + 3 * (4.choose 3 - 4 + 3 - 1) < 16` holds, the `(2)`-shadow design is
`(4.choose 2 - 3 + 1)`-cover-free, `SteinerBetti.theorem7'` holds at equality
`4 * 140 = 16.choose 3`, and `SteinerBetti.corollary8'` characterizes `fin16BoolQuadBlocks` via its
`2`-shadow ideal total Betti numbers. -/
theorem witness_ag42_corollary8' :
    4 + 3 * ((4 : ℕ).choose 3 - 4 + 3 - 1) < 16 ∧
      IsSteinerSystem 3 4 fin16BoolQuadBlocks ∧
      (shadowDesign 2 fin16BoolQuadBlocks).IsCoverFree ((4 : ℕ).choose 2 - 3 + 1) ∧
      (4 : ℕ).choose 3 * #fin16BoolQuadBlocks = (16 : ℕ).choose 3 ∧
      ∀ i ≤ (4 : ℕ).choose (3 - 1) - 1,
        bettiNumber ℚ (shadowIdeal ℚ 2 fin16BoolQuadBlocks) i =
          ((16 : ℕ).choose 3 / (4 : ℕ).choose 3).choose i := by
  have hthresh : 4 + 3 * ((4 : ℕ).choose 3 - 4 + 3 - 1) < 16 := by decide
  obtain ⟨_, hS, hcard, hbetti⟩ := witness_sqs16_corollary5'
  have hk : ∀ b ∈ fin16BoolQuadBlocks, #b = 4 := fun b hb ↦ hS.card_block hb
  have hc16 : (16 : ℕ).choose 3 / (4 : ℕ).choose 3 = 140 := by decide
  have hcor := (corollary8' (K := ℚ) (t := 3) (k := 4) (n := 16)
    (by decide) (by decide) hthresh hk).mp hS
  have hcf5 : (shadowDesign 2 fin16BoolQuadBlocks).IsCoverFree ((4 : ℕ).choose 2 - 1) :=
    shadowDesign_isCoverFree_of_isSteinerSystem hS (by decide) (by decide)
  have hcf4 : (shadowDesign 2 fin16BoolQuadBlocks).IsCoverFree ((4 : ℕ).choose 2 - 3 + 1) :=
    hcf5.mono_left (by decide)
  have hmul : (4 : ℕ).choose 3 * #fin16BoolQuadBlocks = (16 : ℕ).choose 3 := by
    rw [hcard]
    decide
  refine ⟨hthresh, hS, hcf4, hmul, fun i hi ↦ ?_⟩
  have hhi : i ≤ 5 := by
    have hc42 : (4 : ℕ).choose (3 - 1) - 1 = 5 := by decide
    omega
  simpa only [hc16] using hbetti i hhi

/-- Sharpness of `2 ≤ t` in `SteinerBetti.theorem7'`: at `t = 1`, `k = 2`, `n = 4`, the
`2`-uniform family `B = {{0, 1}, {0, 2}}` satisfies the threshold
`2 + 1 * (2.choose 1 - 2 + 1 - 1) < 4`, its `0`-shadow design `shadowDesign 0 B = {{∅}}` is
`(2.choose 0 - 1 + 1)`-cover-free, and `2.choose 1 * #B = 4.choose 1`, yet
`¬ IsSteinerSystem 1 2 B` because point `0` lies in two blocks and point `3` in none. -/
theorem witness_t_one_sharpness_theorem7' :
    let B : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
    2 + 1 * ((2 : ℕ).choose 1 - 2 + 1 - 1) < 4 ∧
      (∀ b ∈ B, #b = 2) ∧
      (shadowDesign 0 B).IsCoverFree ((2 : ℕ).choose 0 - 1 + 1) ∧
      (2 : ℕ).choose 1 * #B = (4 : ℕ).choose 1 ∧
      ¬ IsSteinerSystem 1 2 B := by
  let b₁ : Finset (Fin 4) := {0, 1}
  let b₂ : Finset (Fin 4) := {0, 2}
  let B : Finset (Finset (Fin 4)) := {b₁, b₂}
  have hk : ∀ b ∈ B, #b = 2 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb2
    · decide
    · rw [Finset.mem_singleton.mp hb2]; decide
  have hsd : shadowDesign 0 B = {{∅}} := by
    rw [shadowDesign_eq]
    decide
  have hcf : (shadowDesign 0 B).IsCoverFree ((2 : ℕ).choose 0 - 1 + 1) := by
    rw [hsd, Finset.isCoverFree_def]
    refine ⟨fun X hX ↦ ?_, fun X hX ℬ hℬ _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hX]
      exact Finset.singleton_nonempty ∅
    · obtain rfl : X = {∅} := Finset.mem_singleton.mp hX
      refine ⟨∅, Finset.mem_singleton_self ∅, fun Y hY _ ↦ ?_⟩
      obtain ⟨hYmem, hYne⟩ := hℬ Y hY
      exact hYne (Finset.mem_singleton.mp hYmem)
  refine ⟨by decide, hk, hcf, by decide, fun hS ↦ ?_⟩
  have hcnt := hS.card_filter_subset_eq (T := {0}) (by decide)
  have hfilt : B.filter ({0} ⊆ ·) = B := Finset.filter_true_of_mem fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb2
    · decide
    · rw [Finset.mem_singleton.mp hb2]; decide
  rw [hfilt] at hcnt
  have hcard : #B = 2 := by decide
  omega

/-- Sharpness of `2 ≤ t` in `SteinerBetti.corollary8'`: at `t = 1`, `k = 2`, `n = 4`, the
`2`-uniform partition `B = {{0, 1}, {2, 3}}` satisfies `2 + 1 * (2.choose 1 - 2 + 1 - 1) < 4`,
`(2 : ℕ).choose 1 ∣ (4 : ℕ).choose 1`, and is a genuine Steiner system `S(1, 2, 4)`, yet
`shadowBlocks 0 B` collapses to a single `1`-element block `{⟨∅, rfl⟩}` so
`bettiNumber K (shadowIdeal K (1 - 1) B) 1 = 1 ≠ 2 = (4.choose 1 / 2.choose 1).choose 1`. -/
theorem witness_t_one_sharpness_corollary8' (K : Type*) [Field K] :
    let B : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    2 + 1 * ((2 : ℕ).choose 1 - 2 + 1 - 1) < 4 ∧
      IsSteinerSystem 1 2 B ∧
      (2 : ℕ).choose 1 ∣ (4 : ℕ).choose 1 ∧
      bettiNumber K (shadowIdeal K (1 - 1) B) 1 ≠
        ((4 : ℕ).choose 1 / (2 : ℕ).choose 1).choose 1 := by
  intro B
  have hk : ∀ b ∈ B, #b = 2 := by
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide
  have hS : IsSteinerSystem 1 2 B := by
    rw [isSteinerSystem_iff]
    refine ⟨hk, fun T hT ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT
    fin_cases x <;> decide
  have hsb_card : ∀ β ∈ shadowBlocks (1 - 1) B, #β = 1 := by
    have h20 : (2 : ℕ).choose (1 - 1) = 1 := by decide
    exact h20 ▸ shadowBlocks_card_eq (s := 1 - 1) hk
  have hcf : MvPolynomial.IsCoverFreeMonomialIdeal 1 (shadowIdeal K (1 - 1) B) := by
    rw [isCoverFreeMonomialIdeal_shadowIdeal_iff hk, shadowDesign_isCoverFree_iff_shadowBlocks]
    exact isCoverFree_one_of_card_eq (by decide : 1 ≤ 1) hsb_card
  have hb1_raw := ((MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq
    (k := K) (isMonomialIdeal_shadowIdeal K (1 - 1) B) 1).mp hcf) 1 le_rfl
  have hcard_min : #(MvPolynomial.minimalMonomialFinset (shadowIdeal K (1 - 1) B)) =
      #(shadowBlocks (1 - 1) B) :=
    card_minimalMonomialFinset_blockIdeal hsb_card
  have hb1 : bettiNumber K (shadowIdeal K (1 - 1) B) 1 = #(shadowBlocks (1 - 1) B) := by
    rw [bettiNumber_def, hb1_raw, hcard_min, Nat.choose_one_right]
  have hsb_eq : #(shadowBlocks (1 - 1) B) = 1 := by
    classical
    have hsub : shadowBlocks 0 B = {shadowBlock 0 {0, 1}} := by
      rw [shadowBlocks_eq]
      ext β
      rw [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨m, _, rfl⟩
        ext S
        have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2
        simp only [mem_shadowBlock_iff, hS0, Finset.empty_subset]
      · rintro rfl
        exact ⟨{0, 1}, Finset.mem_insert_self _ _, rfl⟩
    rw [show (1 - 1 : ℕ) = 0 from rfl, hsub, Finset.card_singleton]
  have hne : bettiNumber K (shadowIdeal K (1 - 1) B) 1 ≠
      ((4 : ℕ).choose 1 / (2 : ℕ).choose 1).choose 1 := by
    rw [hb1, hsb_eq]
    decide
  exact ⟨by decide, hS, by decide, hne⟩

end WitnessesAndSharpness

end Papers.arxiv_2609_31783
