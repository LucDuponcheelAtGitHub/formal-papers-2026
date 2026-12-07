module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Alesandroni, Christopher Chin, and Noah Ripke, "Characterizing Steiner systems via
Betti numbers of monomial ideals", arXiv:2609.31783v1 (arXiv:2609.31783v1),
https://arxiv.org/abs/2609.31783v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_31783.Defs
public import PaperLib.Combinatorics.BlockDesign.SteinerTriple

/-!
# Characterization of Steiner Triple Systems via Betti Numbers

Complete formalization of Section 2 (*Characterization of `STS(n)`*) of Guillermo Alesandroni,
Christopher Chin, and Noah Ripke, *Characterizing Steiner systems via Betti numbers of monomial
ideals* (`arXiv:2609.31783`).

Given a collection `B` of `k`-blocks on `Fin n` (and more generally on a finite type `V` where
appropriate), we establish:
1. Cover-freeness of `S(2, k, n)` block families (`Papers.arxiv_2609_31783.lemma6`,
   `Papers.arxiv_2609_31783.lemma6_of_two_le`) together with sharpness at `k = 0`
   (`Papers.arxiv_2609_31783.not_lemma6_zero`).
2. The forward total Betti number formula for `S(2, k, n)` Steiner ideals in all homological
   degrees `s ≤ k - 1` (`Papers.arxiv_2609_31783.theorem7`, `Papers.arxiv_2609_31783.theorem7_eq`,
   `Papers.arxiv_2609_31783.theorem7_of_two_le`).
3. Existence of private points inside blocks containing a public `2`-subset under
   `(k - 1)`-cover-freeness (`Papers.arxiv_2609_31783.lemma8`,
   `Papers.arxiv_2609_31783.exists_block_isPrivatePoint_of_isPublic`,
   `Papers.arxiv_2609_31783.exists_block_isPrivatePoint_of_two_le_card_inter`), together with the
   carrier reduction `Papers.arxiv_2609_31783.erase_privatePoint_reduce` deleting a block with a
   private point.
4. Extremal block-count bounds and equality rigidity (`4 < n`) for `2`-cover-free `3`-uniform
   families (`Papers.arxiv_2609_31783.lemma9_fintype`, `Papers.arxiv_2609_31783.lemma9`,
   `Papers.arxiv_2609_31783.lemma9_rat`), with explicit boundary counterexamples on `Fin 4` and
   `Fin 5` (`Papers.arxiv_2609_31783.witness_lemma9_finFour_equality`,
   `Papers.arxiv_2609_31783.witness_lemma9_finFive_natDiv_obstruction`).
5. The combinatorial cover-free criterion for Steiner triple systems `STS(n)` when `4 < n`
   (`Papers.arxiv_2609_31783.corollary10`, `Papers.arxiv_2609_31783.corollary10_of_dvd`,
   `Papers.arxiv_2609_31783.corollary10_rat`).
6. The bidirectional total Betti number characterization of `STS(n)` via `b₁` and `b₂` of the
   block ideal for `4 < n` (`Papers.arxiv_2609_31783.theorem11`,
   `Papers.arxiv_2609_31783.theorem11_mul`, `Papers.arxiv_2609_31783.theorem11_rat`), together
   with the Fano plane `STS(7)` witness (`Papers.arxiv_2609_31783.witness_fano_theorem11`) and the
   `n = 4` sharpness witness (`Papers.arxiv_2609_31783.witness_theorem11_finFour_sharpness`).

## Main declarations

* `Papers.arxiv_2609_31783.lemma6`, `Papers.arxiv_2609_31783.lemma6_of_two_le`,
  `Papers.arxiv_2609_31783.not_lemma6_zero`: `(k - 1)`-cover-freeness of `S(2, k, n)` block
  families and `k = 0` sharpness witness.
* `Papers.arxiv_2609_31783.IsSteinerSystem.card_mul_pred`, `Papers.arxiv_2609_31783.theorem7`,
  `Papers.arxiv_2609_31783.theorem7_eq`, `Papers.arxiv_2609_31783.theorem7_of_two_le`: divisibility
  `k * (k - 1) ∣ n * (n - 1)` and total Betti formula for `S(2, k, n)` Steiner ideals.
* `Papers.arxiv_2609_31783.lemma8`,
  `Papers.arxiv_2609_31783.exists_block_isPrivatePoint_of_isPublic`,
  `Papers.arxiv_2609_31783.exists_block_isPrivatePoint_of_two_le_card_inter`,
  `Papers.arxiv_2609_31783.erase_privatePoint_reduce`: private-point existence from public
  `2`-subsets and inductive private-point deletion onto `{y : V // y ≠ x}`.
* `Papers.arxiv_2609_31783.card_mul_le_of_card_inter_le_one`,
  `Papers.arxiv_2609_31783.isSteinerSystem_two_of_card_inter_le_one`: pairwise `≤ 1`-intersection
  block-count bound and equality criterion for `S(2, k, n)`.
* `Papers.arxiv_2609_31783.lemma9_fintype`, `Papers.arxiv_2609_31783.lemma9`,
  `Papers.arxiv_2609_31783.lemma9_rat`,
  `Papers.arxiv_2609_31783.witness_lemma9_finFour_equality`,
  `Papers.arxiv_2609_31783.witness_lemma9_finFive_natDiv_obstruction`: extremal bound
  `6 * #B ≤ n * (n - 1)` and `4 < n` equality characterization for `2`-cover-free `3`-uniform
  families, plus boundary witnesses.
* `Papers.arxiv_2609_31783.corollary10`, `Papers.arxiv_2609_31783.corollary10_of_dvd`,
  `Papers.arxiv_2609_31783.corollary10_rat`: `2`-cover-free extremal `3`-uniform families of size
  `n * (n - 1) / 6` (`4 < n`) are `STS(n)`.
* `Papers.arxiv_2609_31783.isSteinerSystem_two_three_iff_isSteinerTriple`,
  `Papers.arxiv_2609_31783.theorem11`, `Papers.arxiv_2609_31783.theorem11_mul`,
  `Papers.arxiv_2609_31783.theorem11_rat`, `Papers.arxiv_2609_31783.witness_fano_theorem11`,
  `Papers.arxiv_2609_31783.witness_theorem11_finFour_sharpness`: characterization of `STS(n)`
  (`4 < n`) by the first two total Betti numbers of `M_B`, bridge to `IsSteinerTriple`, Fano plane
  witness, and `n = 4` sharpness witness.

## Source correspondence

* `main.tex`:
  - Section 2, `\label{Lemma 6}` (lines 195–202): `Papers.arxiv_2609_31783.lemma6`,
    `Papers.arxiv_2609_31783.lemma6_of_two_le`, `Papers.arxiv_2609_31783.not_lemma6_zero`.
  - Section 2, `\label{Th 7}` (lines 204–212):
    `Papers.arxiv_2609_31783.IsSteinerSystem.card_mul_pred`,
    `Papers.arxiv_2609_31783.theorem7`, `Papers.arxiv_2609_31783.theorem7_eq`,
    `Papers.arxiv_2609_31783.theorem7_of_two_le`.
  - Section 2, `\label{Lemma 8}` (lines 220–226): `Papers.arxiv_2609_31783.lemma8`,
    `Papers.arxiv_2609_31783.exists_block_isPrivatePoint_of_isPublic`,
    `Papers.arxiv_2609_31783.exists_block_isPrivatePoint_of_two_le_card_inter`,
    `Papers.arxiv_2609_31783.erase_privatePoint_reduce`.
  - Section 2, `\label{Lemma 9}` (lines 228–241):
    `Papers.arxiv_2609_31783.card_mul_le_of_card_inter_le_one`,
    `Papers.arxiv_2609_31783.lemma9_fintype`, `Papers.arxiv_2609_31783.lemma9`,
    `Papers.arxiv_2609_31783.lemma9_rat`,
    `Papers.arxiv_2609_31783.witness_lemma9_finFour_equality`,
    `Papers.arxiv_2609_31783.witness_lemma9_finFive_natDiv_obstruction`.
  - Section 2, `\label{Cor 10}` (lines 242–248):
    `Papers.arxiv_2609_31783.isSteinerSystem_two_of_card_inter_le_one`,
    `Papers.arxiv_2609_31783.corollary10`, `Papers.arxiv_2609_31783.corollary10_of_dvd`,
    `Papers.arxiv_2609_31783.corollary10_rat`.
  - Section 2, `\label{Th 11}` (lines 250–257):
    `Papers.arxiv_2609_31783.isSteinerSystem_two_three_iff_isSteinerTriple`,
    `Papers.arxiv_2609_31783.theorem11`, `Papers.arxiv_2609_31783.theorem11_mul`,
    `Papers.arxiv_2609_31783.theorem11_rat`, `Papers.arxiv_2609_31783.witness_fano_theorem11`,
    `Papers.arxiv_2609_31783.witness_theorem11_finFour_sharpness`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31783

/-! ### 1. Cover-freeness and forward Betti numbers of `S(2, k, n)` -/

section CoverFreeAndForwardBetti

/-- Every Steiner system `S(2, k, n)` with `1 ≤ k` is `(k - 1)`-cover-free. -/
theorem lemma6 {n k : ℕ} {B : Finset (Finset (Fin n))} (hk : 1 ≤ k)
    (hB : IsSteinerSystem 2 k B) :
    B.IsCoverFree (k - 1) := by
  rw [Finset.isCoverFree_iff]
  refine ⟨fun m hm ↦ Finset.card_pos.mp (by have := hB.card_block hm; omega),
    fun m hm C hC hCcard hcov ↦ ?_⟩
  have hsub : m ⊆ C.biUnion (fun c ↦ m ∩ c) := fun x hxm ↦ by
    obtain ⟨c, hcC, hxc⟩ := Finset.mem_biUnion.mp (hcov hxm)
    exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_inter.mpr ⟨hxm, hxc⟩⟩
  have hle1 : #m ≤ ∑ c ∈ C, #(m ∩ c) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle2 : ∑ c ∈ C, #(m ∩ c) ≤ #C • 1 := by
    refine Finset.sum_le_card_nsmul C (fun c ↦ #(m ∩ c)) 1 fun c hcC ↦ ?_
    obtain ⟨hcne, hcB⟩ := Finset.mem_erase.mp (hC hcC)
    have hlt := hB.card_inter_lt hm hcB hcne.symm
    omega
  rw [smul_eq_mul, mul_one] at hle2
  have hm_card := hB.card_block hm
  omega

/-- Every Steiner system `S(2, k, n)` on at least `2` points (`2 ≤ n`) is `(k - 1)`-cover-free. -/
theorem lemma6_of_two_le {n k : ℕ} {B : Finset (Finset (Fin n))} (hn : 2 ≤ n)
    (hB : IsSteinerSystem 2 k B) :
    B.IsCoverFree (k - 1) := by
  have hk : 2 ≤ k := (((isSteinerSystem_def 2 k B).mp hB).le_of_isTDesign hn).1
  exact lemma6 (by omega) hB

/-- Sharpness of `1 ≤ k` in `SteinerBetti.lemma6`: on `Fin 1`, the degenerate `0`-uniform family
`{∅}` satisfies `IsSteinerSystem 2 0 {∅}` vacuously yet fails `(0 - 1)`-cover-freeness. -/
theorem not_lemma6_zero :
    IsSteinerSystem 2 0 ({∅} : Finset (Finset (Fin 1))) ∧
      ¬ ({∅} : Finset (Finset (Fin 1))).IsCoverFree (0 - 1) := by
  refine ⟨isSteinerSystem_iff.mpr ⟨?_, ?_⟩, fun hcf ↦ ?_⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb, Finset.card_empty]
  · intro T hT
    have hle : #T ≤ 1 := by simpa using Finset.card_le_univ T
    omega
  · exact Finset.not_nonempty_empty (hcf.nonempty_of_mem (Finset.mem_singleton_self ∅))

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [show 2 * q * (2 * q - 1) = 2 * (q * (2 * q - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · simp only [Nat.add_sub_cancel]
    rw [show (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) by ring,
      Nat.mul_div_cancel_left _ (by decide)]

/-- Ordered-pair double-counting identity for any Steiner system `S(2, k, n)`:
`#B * (k * (k - 1)) = n * (n - 1)`. -/
theorem IsSteinerSystem.card_mul_pred {n k : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsSteinerSystem 2 k B) :
    #B * (k * (k - 1)) = n * (n - 1) := by
  calc
    #B * (k * (k - 1)) = #B * (2 * k.choose 2) := by rw [two_mul_choose_two]
    _ = 2 * (#B * k.choose 2) := by ring
    _ = 2 * n.choose 2 := by rw [hB.card_mul_choose]
    _ = n * (n - 1) := two_mul_choose_two n

/-- For any Steiner system `S(2, k, n)` with `2 ≤ k` and any field `K`, `k * (k - 1)` divides
`n * (n - 1)` and the total Betti numbers of `blockIdeal K B` satisfy
`bettiNumber K (blockIdeal K B) s = (n * (n - 1) / (k * (k - 1))).choose s` for all `s ≤ k - 1`. -/
theorem theorem7 {n k : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hk : 2 ≤ k) (hB : IsSteinerSystem 2 k B) :
    k * (k - 1) ∣ n * (n - 1) ∧
      ∀ s ≤ k - 1,
        bettiNumber K (blockIdeal K B) s = (n * (n - 1) / (k * (k - 1))).choose s := by
  have hmul : #B * (k * (k - 1)) = n * (n - 1) := hB.card_mul_pred
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hcard : #B = n * (n - 1) / (k * (k - 1)) := by
    rw [← hmul, Nat.mul_div_cancel _ hpos]
  have hcf : B.IsCoverFree (k - 1) := lemma6 (by omega) hB
  refine ⟨⟨#B, by rw [← hmul, mul_comm]⟩, fun s hs ↦ ?_⟩
  rw [← hcard]
  exact (lemma5_blockIdeal_forall (K := K) (fun b hb ↦ hB.card_block hb) (k - 1)).mp hcf s hs

/-- Direct equality form of `SteinerBetti.theorem7` at a single homological degree `s ≤ k - 1`. -/
theorem theorem7_eq {n k s : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hk : 2 ≤ k) (hB : IsSteinerSystem 2 k B) (hs : s ≤ k - 1) :
    bettiNumber K (blockIdeal K B) s = (n * (n - 1) / (k * (k - 1))).choose s :=
  (theorem7 K hk hB).2 s hs

/-- Variant of `SteinerBetti.theorem7` assuming `2 ≤ n` in place of `2 ≤ k`. -/
theorem theorem7_of_two_le {n k : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hn : 2 ≤ n) (hB : IsSteinerSystem 2 k B) :
    k * (k - 1) ∣ n * (n - 1) ∧
      ∀ s ≤ k - 1,
        bettiNumber K (blockIdeal K B) s = (n * (n - 1) / (k * (k - 1))).choose s :=
  theorem7 K (((isSteinerSystem_def 2 k B).mp hB).le_of_isTDesign hn).1 hB

end CoverFreeAndForwardBetti

/-! ### 2. Private points from public `2`-blocks and private-point deletion -/

section PrivatePointReduction

/-- In a `(k - 1)`-cover-free `k`-uniform family `B`, every block `m ∈ B` containing a public
`2`-element subset `e ⊆ m` contains a private point `x ∈ m`. -/
theorem lemma8 {V : Type*} {k : ℕ} {B : Finset (Finset V)}
    (hcf : B.IsCoverFree (k - 1)) (hk : ∀ b ∈ B, #b = k) {m : Finset V} (hm : m ∈ B)
    (hpub : ∃ e ⊆ m, #e = 2 ∧ IsPublic B e) :
    ∃ x ∈ m, IsPrivatePoint B x := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨e, hem, he_card, he_pub⟩ := hpub
  have hk2 : 2 ≤ k := by
    have hle := Finset.card_le_card hem
    rw [he_card, hk m hm] at hle
    exact hle
  obtain ⟨m', hm'B, hm'ne, hem'⟩ := exists_mem_ne_of_isPublic he_pub m
  have hforall : ∀ x ∈ m \ e, ∃ b ∈ B, b ≠ m ∧ x ∈ b := fun x hx ↦ by
    have hxm : x ∈ m := (Finset.mem_sdiff.mp hx).1
    exact exists_mem_ne_of_isPublicPoint
      (isPublicPoint_of_mem_of_not_isPrivatePoint hm hxm (hno x hxm)) m
  choose f hf using hforall
  let C : Finset (Finset V) := insert m' ((m \ e).attach.image fun x ↦ f x.1 x.2)
  have hCB : ∀ c ∈ C, c ∈ B ∧ c ≠ m := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact ⟨hm'B, hm'ne⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc'
      exact ⟨(hf x.1 x.2).1, (hf x.1 x.2).2.1⟩
  have hCcard : #C ≤ k - 1 := by
    have hsdiff : #(m \ e) = k - 2 := by
      rw [Finset.card_sdiff_of_subset hem, hk m hm, he_card]
    calc
      #C ≤ #((m \ e).attach.image fun x ↦ f x.1 x.2) + 1 := Finset.card_insert_le _ _
      _ ≤ #(m \ e).attach + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = #(m \ e) + 1 := by rw [Finset.card_attach]
      _ = k - 1 := by omega
  obtain ⟨y, hym, hyC⟩ := ((Finset.isCoverFree_def (k - 1) B).mp hcf).2 m hm C hCB hCcard
  by_cases hye : y ∈ e
  · exact hyC m' (Finset.mem_insert_self _ _) (hem' hye)
  · have hys : y ∈ m \ e := Finset.mem_sdiff.mpr ⟨hym, hye⟩
    have hmemC : f y hys ∈ C :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨y, hys⟩))
    exact hyC (f y hys) hmemC (hf y hys).2.2

/-- If `B` is a `(k - 1)`-cover-free `k`-uniform family and some `2`-element set is public in `B`,
then some block `m ∈ B` contains a private point `x ∈ m`. -/
theorem exists_block_isPrivatePoint_of_isPublic {V : Type*} {k : ℕ} {B : Finset (Finset V)}
    (hcf : B.IsCoverFree (k - 1)) (hk : ∀ b ∈ B, #b = k)
    (hpub : ∃ e : Finset V, #e = 2 ∧ IsPublic B e) :
    ∃ m ∈ B, ∃ x ∈ m, IsPrivatePoint B x := by
  obtain ⟨e, he_card, he_pub⟩ := hpub
  obtain ⟨m, hmB, _, _, _, hem, _⟩ := isPublic_iff_exists_two.mp he_pub
  obtain ⟨x, hxm, hxpriv⟩ := lemma8 hcf hk hmB ⟨e, hem, he_card, he_pub⟩
  exact ⟨m, hmB, x, hxm, hxpriv⟩

/-- If `B` is a `(k - 1)`-cover-free `k`-uniform family and two distinct blocks `m₁, m₂ ∈ B`
intersect in at least `2` points, then some block `m ∈ B` contains a private point `x ∈ m`. -/
theorem exists_block_isPrivatePoint_of_two_le_card_inter {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Finset (Finset V)} (hcf : B.IsCoverFree (k - 1)) (hk : ∀ b ∈ B, #b = k)
    {m₁ m₂ : Finset V} (hm₁ : m₁ ∈ B) (hm₂ : m₂ ∈ B) (hne : m₁ ≠ m₂)
    (hinter : 2 ≤ #(m₁ ∩ m₂)) :
    ∃ m ∈ B, ∃ x ∈ m, IsPrivatePoint B x := by
  obtain ⟨e, he_sub, he_card⟩ := Finset.exists_subset_card_eq hinter
  have he_pub : IsPublic B e := isPublic_iff_exists_two.mpr
    ⟨m₁, hm₁, m₂, hm₂, hne, he_sub.trans Finset.inter_subset_left,
      he_sub.trans Finset.inter_subset_right⟩
  exact exists_block_isPrivatePoint_of_isPublic hcf hk ⟨e, he_card, he_pub⟩

/-- Deleting a block `m ∈ B` containing a private point `x ∈ m` of a `k`-uniform family `B` on a
finite type `V` and restricting the remaining blocks to `{y : V // y ≠ x}` produces a `k`-uniform
family `B'` with `#B' + 1 = #B`, preservation of `r`-cover-freeness for every `r`, and
`Fintype.card {y : V // y ≠ x} + 1 = Fintype.card V`. -/
theorem erase_privatePoint_reduce {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {B : Finset (Finset V)} (hk : ∀ b ∈ B, #b = k) {m : Finset V} (hm : m ∈ B)
    {x : V} (hx : x ∈ m) (hpriv : IsPrivatePoint B x) :
    ∃ B' : Finset (Finset {y : V // y ≠ x}),
      #B' + 1 = #B ∧
        (∀ b ∈ B', #b = k) ∧
        (∀ {r : ℕ}, B.IsCoverFree r → B'.IsCoverFree r) ∧
        Fintype.card {y : V // y ≠ x} + 1 = Fintype.card V := by
  have hpriv_set : IsPrivate B {x} := (isPrivatePoint_def B x).mp hpriv
  have hnot_mem : ∀ b ∈ B.erase m, x ∉ b := by
    intro b hb hxb
    obtain ⟨hbne, hbB⟩ := Finset.mem_erase.mp hb
    have hbm : b = m :=
      (eq_privateBlock hpriv_set hbB (Finset.singleton_subset_iff.mpr hxb)).trans
        (eq_privateBlock hpriv_set hm (Finset.singleton_subset_iff.mpr hx)).symm
    exact hbne hbm
  let emb : {y : V // y ≠ x} ↪ V := Function.Embedding.subtype (· ≠ x)
  let B' : Finset (Finset {y : V // y ≠ x}) := (B.erase m).image fun b ↦ b.subtype (· ≠ x)
  have hmap_sub : ∀ b ∈ B.erase m, (b.subtype (· ≠ x)).map emb = b := by
    intro b hb
    ext y
    simp only [emb, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
      Finset.mem_subtype]
    refine ⟨?_, fun hy ↦ ⟨y, fun hyx ↦ hnot_mem b hb (hyx ▸ hy), hy, rfl⟩⟩
    rintro ⟨a, _, hab, rfl⟩
    exact hab
  have hB'_map : B'.map (Finset.mapEmbedding emb).toEmbedding = B.erase m := by
    ext b
    simp only [B', Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    refine ⟨?_, fun hb ↦ ⟨b.subtype (· ≠ x), ⟨b, hb, rfl⟩, hmap_sub b hb⟩⟩
    rintro ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
    rwa [hmap_sub b₀ hb₀]
  have hcardB' : #B' + 1 = #B := by
    have hc : #B' = #(B.erase m) := by rw [← hB'_map, Finset.card_map]
    rw [hc, Finset.card_erase_add_one hm]
  have hkB' : ∀ b' ∈ B', #b' = k := by
    intro b' hb'
    have hmem : b'.map emb ∈ B.erase m := by
      rw [← hB'_map]
      exact Finset.mem_map.mpr ⟨b', hb', rfl⟩
    rw [← Finset.card_map emb, hk _ (Finset.erase_subset m B hmem)]
  have hcfB' : ∀ {r : ℕ}, B.IsCoverFree r → B'.IsCoverFree r := by
    intro r hcf
    rw [← Finset.isCoverFree_map_embedding_iff emb, hB'_map]
    exact hcf.subset (Finset.erase_subset m B)
  have hcardV' : Fintype.card {y : V // y ≠ x} + 1 = Fintype.card V := by
    have heq : (Finset.univ : Finset {y : V // y ≠ x}).map emb = Finset.univ.erase x := by
      ext y
      simp [emb]
    have hc : Fintype.card {y : V // y ≠ x} = #(Finset.univ.erase x) := by
      rw [← Finset.card_univ, ← Finset.card_map emb, heq]
    rw [hc, Finset.card_erase_add_one (Finset.mem_univ x), Finset.card_univ]
  exact ⟨B', hcardB', hkB', hcfB', hcardV'⟩

end PrivatePointReduction

/-! ### 3. Extremal bound and equality rigidity for `2`-cover-free `3`-block families -/

section PairwiseInterAndLemma9

private lemma pairwiseDisjoint_powersetCard_two {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} (hinter : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) :
    (B : Set (Finset V)).PairwiseDisjoint (fun b ↦ b.powersetCard 2) := by
  intro m₁ hm₁ m₂ hm₂ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  obtain ⟨hem₁, hecard⟩ := Finset.mem_powersetCard.mp he₁
  have hem₂ := (Finset.mem_powersetCard.mp he₂).1
  have hle : #e ≤ #(m₁ ∩ m₂) := Finset.card_le_card (Finset.subset_inter hem₁ hem₂)
  have h1 := hinter m₁ hm₁ m₂ hm₂ hne
  omega

private lemma card_biUnion_powersetCard_two {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Finset (Finset V)} (hk : ∀ b ∈ B, #b = k)
    (hinter : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) :
    #(B.biUnion (fun b ↦ b.powersetCard 2)) = #B * k.choose 2 := by
  rw [Finset.card_biUnion (pairwiseDisjoint_powersetCard_two hinter)]
  calc
    ∑ b ∈ B, #(b.powersetCard 2) = ∑ _b ∈ B, k.choose 2 := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.card_powersetCard, hk b hb]
    _ = #B * k.choose 2 := by rw [Finset.sum_const, smul_eq_mul]

/-- Any `k`-uniform family `B` on an `n`-element type `V` whose distinct blocks intersect in at
most `1` point satisfies `#B * (k * (k - 1)) ≤ n * (n - 1)`. -/
theorem card_mul_le_of_card_inter_le_one {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {B : Finset (Finset V)} (hn : Fintype.card V = n) (hk : ∀ b ∈ B, #b = k)
    (hinter : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) :
    #B * (k * (k - 1)) ≤ n * (n - 1) := by
  have hsub : B.biUnion (fun b ↦ b.powersetCard 2) ⊆
      (Finset.univ : Finset V).powersetCard 2 := by
    intro e he
    obtain ⟨b, _, heb⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ e, (Finset.mem_powersetCard.mp heb).2⟩
  have hle : #B * k.choose 2 ≤ n.choose 2 := by
    calc
      #B * k.choose 2 = #(B.biUnion (fun b ↦ b.powersetCard 2)) :=
        (card_biUnion_powersetCard_two hk hinter).symm
      _ ≤ #((Finset.univ : Finset V).powersetCard 2) := Finset.card_le_card hsub
      _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, hn]
  calc
    #B * (k * (k - 1)) = 2 * (#B * k.choose 2) := by
      rw [← two_mul_choose_two k]
      ring
    _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hle
    _ = n * (n - 1) := two_mul_choose_two n

/-- Any `k`-uniform family `B` on `Fin n` with `#B * (k * (k - 1)) = n * (n - 1)` whose distinct
blocks intersect in at most `1` point is a Steiner system `S(2, k, n)`. -/
theorem isSteinerSystem_two_of_card_inter_le_one {n k : ℕ} {B : Finset (Finset (Fin n))}
    (hk : ∀ b ∈ B, #b = k) (hcard : #B * (k * (k - 1)) = n * (n - 1))
    (hinter : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) :
    IsSteinerSystem 2 k B := by
  rw [isSteinerSystem_iff]
  refine ⟨hk, fun T hT ↦ ?_⟩
  have hsub : B.biUnion (fun b ↦ b.powersetCard 2) ⊆
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro e he
    obtain ⟨b, _, heb⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ e, (Finset.mem_powersetCard.mp heb).2⟩
  have hcard_eq : #(B.biUnion (fun b ↦ b.powersetCard 2)) =
      #((Finset.univ : Finset (Fin n)).powersetCard 2) := by
    rw [card_biUnion_powersetCard_two hk hinter, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    have h2 : 2 * (#B * k.choose 2) = 2 * n.choose 2 := by
      calc
        2 * (#B * k.choose 2) = #B * (2 * k.choose 2) := by ring
        _ = #B * (k * (k - 1)) := by rw [two_mul_choose_two]
        _ = n * (n - 1) := hcard
        _ = 2 * n.choose 2 := (two_mul_choose_two n).symm
    omega
  have heq : B.biUnion (fun b ↦ b.powersetCard 2) =
      (Finset.univ : Finset (Fin n)).powersetCard 2 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
  have hT_mem : T ∈ B.biUnion (fun b ↦ b.powersetCard 2) := by
    rw [heq, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ T, hT⟩
  obtain ⟨b, hbB, hTb⟩ := Finset.mem_biUnion.mp hT_mem
  have hTsub : T ⊆ b := (Finset.mem_powersetCard.mp hTb).1
  refine Finset.card_eq_one.mpr ⟨b, ?_⟩
  ext b'
  rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hb'B, hTb'⟩ ↦ ?_, fun h ↦ h ▸ ⟨hbB, hTsub⟩⟩
  by_contra hne
  have hle : #T ≤ #(b' ∩ b) := Finset.card_le_card (Finset.subset_inter hTb' hTsub)
  have h1 := hinter b' hb'B b hbB hne
  omega

private lemma six_mul_card_le_of_card_le_three {V : Type*} [Fintype V] {n : ℕ}
    {B : Finset (Finset V)} (hn : Fintype.card V = n) (hn3 : n ≤ 3) (hk : ∀ b ∈ B, #b = 3) :
    6 * #B ≤ n * (n - 1) := by
  classical
  rcases Nat.lt_or_eq_of_le hn3 with hn2 | rfl
  · have hempty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      have hle : #b ≤ n := by
        simpa [hn] using Finset.card_le_univ b
      have h3 := hk b hb
      omega
    simp [hempty]
  · have hsub : B ⊆ {Finset.univ} := by
      intro b hb
      rw [Finset.mem_singleton]
      exact Finset.eq_univ_of_card b ((hk b hb).trans hn.symm)
    have hle : #B ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- For any `2`-cover-free `3`-uniform family `B` on an `n`-element type `V`,
`6 * #B ≤ n * (n - 1)`, and when `4 < n` equality `6 * #B = n * (n - 1)` implies that distinct
blocks share at most `1` point. -/
theorem lemma9_fintype {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {B : Finset (Finset V)} (hn : Fintype.card V = n) (hk : ∀ b ∈ B, #b = 3)
    (hcf : B.IsCoverFree 2) :
    6 * #B ≤ n * (n - 1) ∧
      (4 < n → 6 * #B = n * (n - 1) →
        ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) := by
  induction n generalizing V with
  | zero =>
    exact ⟨six_mul_card_le_of_card_le_three hn (by omega) hk, fun h4 ↦ absurd h4 (by omega)⟩
  | succ m ih =>
    rcases lt_or_ge m 3 with hm3 | hm3
    · exact ⟨six_mul_card_le_of_card_le_three hn (by omega) hk, fun h4 ↦ absurd h4 (by omega)⟩
    · by_cases hpair : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1
      · have hle := card_mul_le_of_card_inter_le_one hn hk hpair
        exact ⟨by omega, fun _ _ ↦ hpair⟩
      · push Not at hpair
        obtain ⟨m₁, hm₁, m₂, hm₂, hne, hinter⟩ := hpair
        obtain ⟨b₀, hb₀, x, hxb₀, hxpriv⟩ :=
          exists_block_isPrivatePoint_of_two_le_card_inter hcf hk hm₁ hm₂ hne hinter
        obtain ⟨B', hcardB', hkB', hcfB', hcardV'⟩ :=
          erase_privatePoint_reduce hk hb₀ hxb₀ hxpriv
        have hcardV'_eq : Fintype.card {y : V // y ≠ x} = m := by omega
        have hih := (ih hcardV'_eq hkB' (hcfB' hcf)).1
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm3
        have hident : ((3 + d) * (3 + d - 1) + 6) + 2 * d = (3 + d + 1) * (3 + d + 1 - 1) := by
          simp only [Nat.add_sub_cancel]
          have hsub : 3 + d - 1 = 2 + d := by omega
          rw [hsub]
          ring
        refine ⟨by omega, fun h4 heq ↦ ?_⟩
        omega

/-- `Fin n` specialization of `SteinerBetti.lemma9_fintype`: for any `2`-cover-free `3`-uniform
family `B` on `Fin n`, `6 * #B ≤ n * (n - 1)`, and when `4 < n` equality holds only if distinct
blocks share at most `1` point. -/
theorem lemma9 {n : ℕ} {B : Finset (Finset (Fin n))} (hk : ∀ b ∈ B, #b = 3)
    (hcf : B.IsCoverFree 2) :
    6 * #B ≤ n * (n - 1) ∧
      (4 < n → 6 * #B = n * (n - 1) →
        ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) :=
  lemma9_fintype (Fintype.card_fin n) hk hcf

private lemma nat_mul_pred_cast_rat (n : ℕ) :
    ((n * (n - 1) : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  rcases n with _ | m
  · simp
  · simp

/-- Exact rational-division formulation of `SteinerBetti.lemma9`:
`(#B : ℚ) ≤ (n * (n - 1) : ℚ) / 6`, with equality for `4 < n` implying pairwise intersection size
at most `1`. -/
theorem lemma9_rat {n : ℕ} {B : Finset (Finset (Fin n))} (hk : ∀ b ∈ B, #b = 3)
    (hcf : B.IsCoverFree 2) :
    (#B : ℚ) ≤ (n * (n - 1) : ℚ) / 6 ∧
      (4 < n → (#B : ℚ) = (n * (n - 1) : ℚ) / 6 →
        ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) := by
  obtain ⟨hle, heq_imp⟩ := lemma9 hk hcf
  refine ⟨?_, fun hn4 hrat ↦ heq_imp hn4 ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 6), ← nat_mul_pred_cast_rat n]
    have hcast : ((6 * #B : ℕ) : ℚ) ≤ ((n * (n - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hle
    linarith [show ((6 * #B : ℕ) : ℚ) = (#B : ℚ) * 6 by push_cast; ring]
  · have hmul : ((6 * #B : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by
      rw [nat_mul_pred_cast_rat n]
      have h6 : (#B : ℚ) * 6 = (n : ℚ) * ((n : ℚ) - 1) :=
        (div_eq_iff (by norm_num : (6 : ℚ) ≠ 0)).mp hrat.symm |>.symm
      calc
        ((6 * #B : ℕ) : ℚ) = (#B : ℚ) * 6 := by push_cast; ring
        _ = (n : ℚ) * ((n : ℚ) - 1) := h6
    exact Nat.cast_injective hmul

/-- Boundary witness at `n = 4` showing sharpness of `4 < n` in `SteinerBetti.lemma9`:
`B = {{0, 1, 2}, {0, 1, 3}}` on `Fin 4` is `3`-uniform and `2`-cover-free with
`6 * #B = 4 * (4 - 1)`, yet its two blocks share `{0, 1}` of cardinality `2`. -/
theorem witness_lemma9_finFour_equality :
    let B : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}}
    (∀ b ∈ B, #b = 3) ∧
      B.IsCoverFree 2 ∧
      6 * #B = 4 * (4 - 1) ∧
      ∃ m₁ ∈ B, ∃ m₂ ∈ B, m₁ ≠ m₂ ∧ m₁ ∩ m₂ = {0, 1} ∧ #(m₁ ∩ m₂) = 2 := by
  let b₁ : Finset (Fin 4) := {0, 1, 2}
  let b₂ : Finset (Fin 4) := {0, 1, 3}
  let B : Finset (Finset (Fin 4)) := {b₁, b₂}
  have hk : ∀ b ∈ B, #b = 3 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb2
    · decide
    · rw [Finset.mem_singleton.mp hb2]; decide
  have hcf : B.IsCoverFree 2 := by
    rw [Finset.isCoverFree_iff]
    refine ⟨fun b hb ↦ Finset.card_pos.mp (by rw [hk b hb]; decide), fun a ha C hC _ hcov ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha2
    · have h2 : (2 : Fin 4) ∈ b₁ := by decide
      obtain ⟨c, hcC, h2c⟩ := Finset.mem_biUnion.mp (hcov h2)
      obtain ⟨hcne, hcB⟩ := Finset.mem_erase.mp (hC hcC)
      rcases Finset.mem_insert.mp hcB with rfl | hc2
      · exact hcne rfl
      · rw [Finset.mem_singleton.mp hc2] at h2c
        revert h2c; decide
    · rw [Finset.mem_singleton.mp ha2] at hC hcov
      have h3 : (3 : Fin 4) ∈ b₂ := by decide
      obtain ⟨c, hcC, h3c⟩ := Finset.mem_biUnion.mp (hcov h3)
      obtain ⟨hcne, hcB⟩ := Finset.mem_erase.mp (hC hcC)
      rcases Finset.mem_insert.mp hcB with rfl | hc2
      · revert h3c; decide
      · exact hcne (Finset.mem_singleton.mp hc2)
  refine ⟨hk, hcf, by decide, b₁, Finset.mem_insert_self _ _,
    b₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide, by decide, by decide⟩

/-- Truncated natural-division witness on `Fin 5`: `B = {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}}` is
`3`-uniform and `2`-cover-free and satisfies `#B = 5 * (5 - 1) / 6` under truncated `ℕ` division,
yet `6 * #B < 5 * (5 - 1)` and distinct blocks share `{3, 4}` of cardinality `2`. -/
theorem witness_lemma9_finFive_natDiv_obstruction :
    let B : Finset (Finset (Fin 5)) := {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}}
    (∀ b ∈ B, #b = 3) ∧
      B.IsCoverFree 2 ∧
      #B = 5 * (5 - 1) / 6 ∧
      6 * #B < 5 * (5 - 1) ∧
      ∃ m₁ ∈ B, ∃ m₂ ∈ B, m₁ ≠ m₂ ∧ m₁ ∩ m₂ = {3, 4} ∧ #(m₁ ∩ m₂) = 2 := by
  let b₀ : Finset (Fin 5) := {0, 3, 4}
  let b₁ : Finset (Fin 5) := {1, 3, 4}
  let b₂ : Finset (Fin 5) := {2, 3, 4}
  let B : Finset (Finset (Fin 5)) := {b₀, b₁, b₂}
  have hk : ∀ b ∈ B, #b = 3 := by
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  have hcf : B.IsCoverFree 2 := by
    rw [Finset.isCoverFree_iff]
    refine ⟨fun b hb ↦ Finset.card_pos.mp (by rw [hk b hb]; decide), fun a ha C hC _ hcov ↦ ?_⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · obtain ⟨c, hcC, h0c⟩ := Finset.mem_biUnion.mp (hcov (by decide : (0 : Fin 5) ∈ b₀))
      obtain ⟨hcne, hcB⟩ := Finset.mem_erase.mp (hC hcC)
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hcB
      rcases hcB with rfl | rfl | rfl
      · exact hcne rfl
      · revert h0c; decide
      · revert h0c; decide
    · obtain ⟨c, hcC, h1c⟩ := Finset.mem_biUnion.mp (hcov (by decide : (1 : Fin 5) ∈ b₁))
      obtain ⟨hcne, hcB⟩ := Finset.mem_erase.mp (hC hcC)
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hcB
      rcases hcB with rfl | rfl | rfl
      · revert h1c; decide
      · exact hcne rfl
      · revert h1c; decide
    · obtain ⟨c, hcC, h2c⟩ := Finset.mem_biUnion.mp (hcov (by decide : (2 : Fin 5) ∈ b₂))
      obtain ⟨hcne, hcB⟩ := Finset.mem_erase.mp (hC hcC)
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hcB
      rcases hcB with rfl | rfl | rfl
      · revert h2c; decide
      · revert h2c; decide
      · exact hcne rfl
  refine ⟨hk, hcf, by decide, by decide, b₀, Finset.mem_insert_self _ _,
    b₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by decide, by decide, by decide⟩

end PairwiseInterAndLemma9

/-! ### 4. Cover-free and Betti characterizations of Steiner triple systems `STS(n)` -/

section Corollary10AndTheorem11

/-- For `4 < n`, every `2`-cover-free `3`-uniform family `B` on `Fin n` with `6 * #B = n * (n - 1)`
is a Steiner triple system `S(2, 3, n)`. -/
theorem corollary10 {n : ℕ} {B : Finset (Finset (Fin n))} (hn : 4 < n)
    (hk : ∀ b ∈ B, #b = 3) (hcard : 6 * #B = n * (n - 1)) (hcf : B.IsCoverFree 2) :
    IsSteinerSystem 2 3 B :=
  isSteinerSystem_two_of_card_inter_le_one hk (by omega) ((lemma9 hk hcf).2 hn hcard)

/-- Exact-division formulation of `SteinerBetti.corollary10` under `6 ∣ n * (n - 1)` and
`#B = n * (n - 1) / 6`. -/
theorem corollary10_of_dvd {n : ℕ} {B : Finset (Finset (Fin n))} (hn : 4 < n)
    (hk : ∀ b ∈ B, #b = 3) (hdiv : 6 ∣ n * (n - 1)) (hcard : #B = n * (n - 1) / 6)
    (hcf : B.IsCoverFree 2) :
    IsSteinerSystem 2 3 B :=
  corollary10 hn hk (by rw [hcard, Nat.mul_div_cancel' hdiv]) hcf

/-- Rational-division formulation of `SteinerBetti.corollary10` under
`(#B : ℚ) = (n * (n - 1) : ℚ) / 6`. -/
theorem corollary10_rat {n : ℕ} {B : Finset (Finset (Fin n))} (hn : 4 < n)
    (hk : ∀ b ∈ B, #b = 3) (hcard : (#B : ℚ) = (n * (n - 1) : ℚ) / 6)
    (hcf : B.IsCoverFree 2) :
    IsSteinerSystem 2 3 B := by
  have hmul : 6 * #B = n * (n - 1) := by
    apply Nat.cast_injective (R := ℚ)
    rw [nat_mul_pred_cast_rat n]
    have h6 : (#B : ℚ) * 6 = (n : ℚ) * ((n : ℚ) - 1) :=
      (div_eq_iff (by norm_num : (6 : ℚ) ≠ 0)).mp hcard.symm |>.symm
    calc
      ((6 * #B : ℕ) : ℚ) = (#B : ℚ) * 6 := by push_cast; ring
      _ = (n : ℚ) * ((n : ℚ) - 1) := h6
  exact corollary10 hn hk hmul hcf

/-- Equivalence between `SteinerBetti.IsSteinerSystem 2 3 B` and `IsSteinerTriple B` on `Fin n`. -/
theorem isSteinerSystem_two_three_iff_isSteinerTriple {n : ℕ}
    (B : Finset (Finset (Fin n))) :
    IsSteinerSystem 2 3 B ↔ IsSteinerTriple B := by
  rw [isSteinerSystem_def, ← Finset.isBIBD_def,
    SteinerTriple.isSteinerTriple_iff_isBIBD, Fintype.card_fin]

/-- For `4 < n` and any `3`-uniform family `B` on `Fin n`, `B` is a Steiner triple system
`S(2, 3, n)` if and only if `6 ∣ n * (n - 1)`, `b₁(S_n / M_B) = n * (n - 1) / 6`, and
`b₂(S_n / M_B) = (n * (n - 1) / 6).choose 2`. -/
theorem theorem11 {n : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hn : 4 < n) (hk : ∀ b ∈ B, #b = 3) :
    IsSteinerSystem 2 3 B ↔
      6 ∣ n * (n - 1) ∧
        bettiNumber K (blockIdeal K B) 1 = n * (n - 1) / 6 ∧
        bettiNumber K (blockIdeal K B) 2 = (n * (n - 1) / 6).choose 2 := by
  constructor
  · intro hB
    obtain ⟨hdiv, hbetti⟩ := theorem7 K (by decide : 2 ≤ 3) hB
    refine ⟨hdiv, ?_, ?_⟩
    · simpa [Nat.choose_one_right] using hbetti 1 (by decide)
    · simpa using hbetti 2 (by decide)
  · rintro ⟨hdiv, hb1, hb2⟩
    have hcard_eq : #B = n * (n - 1) / 6 := by
      rw [← bettiNumber_blockIdeal_one K (by decide : 1 ≤ 3) hk, hb1]
    have hmul : 6 * #B = n * (n - 1) := by
      rw [hcard_eq, Nat.mul_div_cancel' hdiv]
    have hn_mul : 20 ≤ n * (n - 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
      simp only [show 5 + d - 1 = 4 + d by omega]
      nlinarith
    have hcard_ge : 2 + 1 ≤ #B := by omega
    have hcf : B.IsCoverFree 2 := by
      rw [lemma5_blockIdeal_of_le (K := K) hk hcard_ge, hcard_eq]
      exact hb2
    exact corollary10 hn hk hmul hcf

/-- Division-free formulation of `SteinerBetti.theorem11`: for `4 < n` and `3`-uniform `B`, `B` is
an `STS(n)` if and only if `6 * b₁(S_n / M_B) = n * (n - 1)` and `b₂(S_n / M_B) = (b₁).choose 2`.
-/
theorem theorem11_mul {n : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hn : 4 < n) (hk : ∀ b ∈ B, #b = 3) :
    IsSteinerSystem 2 3 B ↔
      6 * bettiNumber K (blockIdeal K B) 1 = n * (n - 1) ∧
        bettiNumber K (blockIdeal K B) 2 = (bettiNumber K (blockIdeal K B) 1).choose 2 := by
  rw [theorem11 K hn hk]
  constructor
  · rintro ⟨hdiv, hb1, hb2⟩
    exact ⟨by rw [hb1, Nat.mul_div_cancel' hdiv], by rw [hb1, hb2]⟩
  · rintro ⟨hmul, hb2⟩
    have hdiv : 6 ∣ n * (n - 1) := ⟨bettiNumber K (blockIdeal K B) 1, hmul.symm⟩
    have hb1 : bettiNumber K (blockIdeal K B) 1 = n * (n - 1) / 6 := by omega
    exact ⟨hdiv, hb1, by rwa [← hb1]⟩

/-- Rational formulation of `SteinerBetti.theorem11`: for `4 < n` and `3`-uniform `B`, `B` is an
`STS(n)` if and only if `(b₁(S_n / M_B) : ℚ) = (n * (n - 1) : ℚ) / 6` and
`b₂(S_n / M_B) = (b₁).choose 2`. -/
theorem theorem11_rat {n : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hn : 4 < n) (hk : ∀ b ∈ B, #b = 3) :
    IsSteinerSystem 2 3 B ↔
      (bettiNumber K (blockIdeal K B) 1 : ℚ) = (n * (n - 1) : ℚ) / 6 ∧
        bettiNumber K (blockIdeal K B) 2 = (bettiNumber K (blockIdeal K B) 1).choose 2 := by
  rw [theorem11_mul K hn hk]
  refine and_congr_left fun _ ↦ ?_
  set b₁ := bettiNumber K (blockIdeal K B) 1
  constructor
  · intro hmul
    rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0), ← nat_mul_pred_cast_rat n]
    calc
      (b₁ : ℚ) * 6 = ((6 * b₁ : ℕ) : ℚ) := by push_cast; ring
      _ = ((n * (n - 1) : ℕ) : ℚ) := by rw [hmul]
  · intro hrat
    apply Nat.cast_injective (R := ℚ)
    rw [nat_mul_pred_cast_rat n]
    have h6 : (b₁ : ℚ) * 6 = (n : ℚ) * ((n : ℚ) - 1) :=
      (div_eq_iff (by norm_num : (6 : ℚ) ≠ 0)).mp hrat.symm |>.symm
    calc
      ((6 * b₁ : ℕ) : ℚ) = (b₁ : ℚ) * 6 := by push_cast; ring
      _ = (n : ℚ) * ((n : ℚ) - 1) := h6

/-- Concrete Fano plane `STS(7)` witness for `SteinerBetti.theorem11`: `SteinerTriple.fanoBlocks`
is a Steiner system `S(2, 3, 7)` whose block ideal over `ℚ` has first two total Betti numbers
`b₁ = 7` and `b₂ = 21`. -/
theorem witness_fano_theorem11 :
    IsSteinerSystem 2 3 SteinerTriple.fanoBlocks ∧
      bettiNumber ℚ (blockIdeal ℚ SteinerTriple.fanoBlocks) 1 = 7 ∧
      bettiNumber ℚ (blockIdeal ℚ SteinerTriple.fanoBlocks) 2 = 21 := by
  have hSTS : IsSteinerSystem 2 3 SteinerTriple.fanoBlocks :=
    (isSteinerSystem_two_three_iff_isSteinerTriple SteinerTriple.fanoBlocks).mpr inferInstance
  have hk : ∀ b ∈ SteinerTriple.fanoBlocks, #b = 3 := fun b hb ↦ hSTS.card_block hb
  obtain ⟨_, hb1, hb2⟩ := (theorem11 ℚ (by decide : 4 < 7) hk).mp hSTS
  exact ⟨hSTS, by rw [hb1], by rw [hb2]; decide⟩

/-- Boundary witness at `n = 4` showing sharpness of `4 < n` in `SteinerBetti.theorem11`:
`B = {{0, 1, 2}, {0, 1, 3}}` on `Fin 4` satisfies `6 * b₁ = 4 * 3`, `b₁ = 4 * 3 / 6`, and
`b₂ = (4 * 3 / 6).choose 2`, yet `¬ IsSteinerSystem 2 3 B`. -/
theorem witness_theorem11_finFour_sharpness (K : Type*) [Field K] :
    let B : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}}
    (∀ b ∈ B, #b = 3) ∧
      6 * bettiNumber K (blockIdeal K B) 1 = 4 * (4 - 1) ∧
      bettiNumber K (blockIdeal K B) 1 = 4 * (4 - 1) / 6 ∧
      bettiNumber K (blockIdeal K B) 2 = (4 * (4 - 1) / 6).choose 2 ∧
      ¬ IsSteinerSystem 2 3 B := by
  intro B
  obtain ⟨hk, hcf, hcard6, m₁, hm₁, m₂, hm₂, hne, _, hinter⟩ := witness_lemma9_finFour_equality
  have hcard6' : 6 * #B = 4 * (4 - 1) := hcard6
  have hcard : #B = 2 := by omega
  have hbetti := (lemma5_blockIdeal_forall (K := K) hk 2).mp hcf
  have hb1 : bettiNumber K (blockIdeal K B) 1 = 2 := by
    rw [hbetti 1 (by decide), hcard]
    decide
  have hb2 : bettiNumber K (blockIdeal K B) 2 = 1 := by
    rw [hbetti 2 (by decide), hcard]
    decide
  refine ⟨hk, by rw [hb1], by rw [hb1], by rw [hb2]; decide, fun hS ↦ ?_⟩
  have hlt := hS.card_inter_lt hm₁ hm₂ hne
  omega

end Corollary10AndTheorem11

end Papers.arxiv_2609_31783
