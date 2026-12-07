module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An isometric embedding of
   the space of non-increasing sequences with non-negative terms into the Gromov-Hausdorff
   space", arXiv:2610.34727v1, https://arxiv.org/abs/2610.34727. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34727.Defs

/-!
# Combinatorial and Rearrangement Lemmas for `arXiv:2610.34727v1`

Formalizes the finite power-set correspondence lemma (Lemma 3.1), the two-element
antitone swap inequality (Lemma 3.2), the permutation rearrangement inequality (Lemma 3.3),
and the minimum-monotone enumeration of $\mathfrak{P}_n^* = \mathfrak{P}_n \setminus \{\emptyset\}$.

## Main declarations

- `Papers.arxiv_2610_34727.NonemptyFinSubset`: type $\mathfrak{P}_n^* = \mathfrak{P}_n \setminus
  \{\emptyset\}$ of nonempty subsets of $[n]$, of cardinality $2^n - 1$.
- `Papers.arxiv_2610_34727.inducedCorr`: correspondence $\Phi^f_g \subseteq \mathfrak{P}_n^*
  \times \mathfrak{P}_n^*$ induced by maps $f, g : \mathfrak{P}_n \to \mathfrak{P}_n$.
- `Papers.arxiv_2610_34727.exists_bijection_subset_inducedCorr`: Lemma 3.1 — existence of a
  bijection $\phi : \mathfrak{P}_n^* \simeq \mathfrak{P}_n^*$ contained in $\Phi^f_g$ whenever
  $g(f(\emptyset)) = \emptyset$.
- `Papers.arxiv_2610_34727.max_abs_sub_le_swap`: Lemma 3.2 — two-pair antitone swap inequality
  $\max(|c_0 - d_0|, |c_1 - d_1|) \le \max(|c_0 - d_1|, |c_1 - d_0|)$.
- `Papers.arxiv_2610_34727.sup_abs_sub_le_perm`: Lemma 3.3 — permutation rearrangement bound
  $\sup_k |c_k - d_k| \le \sup_k |c_k - d_{\sigma(k)}|$ for antitone tuples.
- `Papers.arxiv_2610_34727.exists_min_monotone_equiv`: enumeration $i : \mathfrak{P}_n^*
  \simeq [M]$ making $k \mapsto \min(i^{-1}(k))$ monotone.
- `Papers.arxiv_2610_34727.not_exists_strict_min_equiv_two`,
  `Papers.arxiv_2610_34727.not_exists_strict_min_equiv_of_two_le`: refutation of strict minimum
  ordering for $n = 2$ and all $n \ge 2$.

## Source correspondence

- `ell2GHsp_20261026.tex`, Section 2 (line 137, $\mathfrak{P}_n^*$),
  Section 3 (lines 235–263 Lemma 3.1, lines 276–283 Lemma 3.2,
  lines 284–320 Lemma 3.3, lines 323–334 minimum-ordered enumeration).

## Formalization Notes

- In `ell2GHsp_20261026.tex`, line 324 states strict inequality $\min i^{-1}(m_0) <
  \min i^{-1}(m_1)$ for $m_0 < m_1$; for $n \ge 2$ distinct nonempty subsets of $[n]$ can share
  the same minimum (`not_exists_strict_min_equiv_of_two_le`), so `exists_min_monotone_equiv`
  proves weak monotonicity $m_0 \le m_1 \implies \min i^{-1}(m_0) \le \min i^{-1}(m_1)$, which
  suffices for $(a_{\min i^{-1}(k)})_{k \in [M]} \in \overline{\mathbb{R}^M_+}$.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2610_34727

/-! ### Nonempty power set $\mathfrak{P}_n^* = \mathfrak{P}_n \setminus \{\emptyset\}$ -/

/-- The set $\mathfrak{P}_n^* = \mathfrak{P}_n \setminus \{\emptyset\}$ of nonempty subsets
of $[n]$. -/
abbrev NonemptyFinSubset (n : ℕ) : Type :=
  {x : Finset (Fin n) // x ≠ ∅}

/-- Minimum element of a nonempty subset in `NonemptyFinSubset n`. -/
def NonemptyFinSubset.minElem {n : ℕ} (x : NonemptyFinSubset n) : Fin n :=
  x.1.min' (Finset.nonempty_iff_ne_empty.mpr x.2)

/-- Equational unfolding of `NonemptyFinSubset.minElem`. -/
theorem NonemptyFinSubset.minElem_def {n : ℕ} (x : NonemptyFinSubset n) :
    x.minElem = x.1.min' (Finset.nonempty_iff_ne_empty.mpr x.2) := by
  dsimp only [NonemptyFinSubset.minElem]

/-- `NonemptyFinSubset n` has cardinality $2^n - 1$. -/
theorem card_nonemptyFinSubset (n : ℕ) :
    Fintype.card (NonemptyFinSubset n) = 2 ^ n - 1 := by
  classical
  let e : NonemptyFinSubset n ≃ (Finset.univ.erase (∅ : Finset (Fin n))) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-! ### Lemma 3.1: bijection inside $\Phi^f_g$ -/

/-- Correspondence $\Phi^f_g = \{(x \triangle g(y), f(x) \triangle y) \mid x \ne g(y),\,
f(x) \ne y\} \subseteq \mathfrak{P}_n^* \times \mathfrak{P}_n^*$. -/
def inducedCorr {n : ℕ} (f g : Finset (Fin n) → Finset (Fin n)) :
    Set (NonemptyFinSubset n × NonemptyFinSubset n) :=
  {p | ∃ (x y : Finset (Fin n)) (hx : x ∆ g y ≠ ∅) (hy : f x ∆ y ≠ ∅),
    p = (⟨x ∆ g y, hx⟩, ⟨f x ∆ y, hy⟩)}

/-- Membership characterization of `inducedCorr`. -/
@[simp]
theorem mem_inducedCorr_iff {n : ℕ} {f g : Finset (Fin n) → Finset (Fin n)}
    {p : NonemptyFinSubset n × NonemptyFinSubset n} :
    p ∈ inducedCorr f g ↔
      ∃ (x y : Finset (Fin n)) (hx : x ∆ g y ≠ ∅) (hy : f x ∆ y ≠ ∅),
        p = (⟨x ∆ g y, hx⟩, ⟨f x ∆ y, hy⟩) :=
  Iff.rfl

private lemma card_le_finCorrImage_inducedCorr {n : ℕ}
    {f g : Finset (Fin n) → Finset (Fin n)} (hgf : g (f ∅) = ∅)
    (A : Finset (NonemptyFinSubset n)) :
    A.card ≤ (finCorrImage (inducedCorr f g) A).card := by
  classical
  let B : Finset (NonemptyFinSubset n) := finCorrImage (inducedCorr f g) A
  let B₀ : Finset (Finset (Fin n)) := insert ∅ (B.image Subtype.val)
  have hnotmem : (∅ : Finset (Fin n)) ∉ B.image Subtype.val := by
    simp only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right, not_exists]
    intro hne _
    exact hne rfl
  have hcardB₀ : B₀.card = B.card + 1 :=
    (Finset.card_insert_of_notMem hnotmem).trans
      (by rw [Finset.card_image_of_injective B Subtype.val_injective])
  have hmemB₀ : ∀ (a : A) (y : Finset (Fin n)), f (a.1.1 ∆ g y) ∆ y ∈ B₀ := by
    intro a y
    set z : Finset (Fin n) := f (a.1.1 ∆ g y) ∆ y
    by_cases hz : z = ∅
    · rw [hz]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨⟨z, hz⟩, ?_, rfl⟩
      rw [mem_finCorrImage_iff]
      refine ⟨a.1, a.2, ?_⟩
      rw [mem_inducedCorr_iff]
      have hcancel : (a.1.1 ∆ g y) ∆ g y = a.1.1 := symmDiff_symmDiff_cancel_right (g y) a.1.1
      have hx : (a.1.1 ∆ g y) ∆ g y ≠ ∅ := by
        rw [hcancel]
        exact a.1.2
      refine ⟨a.1.1 ∆ g y, y, hx, hz, Prod.ext ?_ rfl⟩
      exact Subtype.ext hcancel.symm
  let ι : A × Finset (Fin n) → Finset (Fin n) × B₀ :=
    fun p ↦ (p.1.1.1 ∆ g p.2, ⟨f (p.1.1.1 ∆ g p.2) ∆ p.2, hmemB₀ p.1 p.2⟩)
  let origin : Finset (Fin n) × B₀ := (∅, ⟨∅, Finset.mem_insert_self _ _⟩)
  have hne_origin : ∀ p : A × Finset (Fin n), ι p ≠ origin := by
    rintro ⟨a, y⟩ h
    have h₁ : a.1.1 ∆ g y = ∅ := congrArg Prod.fst h
    have h₂ : f (a.1.1 ∆ g y) ∆ y = ∅ := congrArg (fun q ↦ q.2.1) h
    rw [h₁] at h₂
    have ha : a.1.1 = g y := symmDiff_eq_bot.mp h₁
    have hy : f ∅ = y := symmDiff_eq_bot.mp h₂
    apply a.1.2
    rw [ha, ← hy, hgf]
  have hinj : Function.Injective ι := by
    rintro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ h
    have h₁ : a₁.1.1 ∆ g y₁ = a₂.1.1 ∆ g y₂ := congrArg Prod.fst h
    have h₂ : f (a₁.1.1 ∆ g y₁) ∆ y₁ = f (a₂.1.1 ∆ g y₂) ∆ y₂ := congrArg (fun q ↦ q.2.1) h
    rw [h₁] at h₂
    have hy : y₁ = y₂ := symmDiff_right_injective (f (a₂.1.1 ∆ g y₂)) h₂
    subst hy
    have ha : a₁.1.1 = a₂.1.1 := symmDiff_left_injective (g y₁) h₁
    exact Prod.ext (Subtype.ext (Subtype.ext ha)) rfl
  have hcard_le :
      Fintype.card (A × Finset (Fin n)) ≤
        ((Finset.univ : Finset (Finset (Fin n) × B₀)).erase origin).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun p ↦ ⟨ι p, Finset.mem_erase.mpr
      ⟨hne_origin p, Finset.mem_univ _⟩⟩) ?_
    intro p q hpq
    exact hinj (congrArg Subtype.val hpq)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_finset, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ origin), Finset.card_univ, hcardB₀] at hcard_le
  rw [Nat.mul_comm (2 ^ n) (B.card + 1)] at hcard_le
  have hpow : 0 < (B.card + 1) * 2 ^ n := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos n)
  have hlt : A.card * 2 ^ n < (B.card + 1) * 2 ^ n :=
    lt_of_le_of_lt hcard_le (Nat.sub_lt hpow zero_lt_one)
  have hlt' : A.card < B.card + 1 := Nat.lt_of_mul_lt_mul_right hlt
  exact Nat.le_of_lt_succ hlt'

/-- Lemma 3.1: if $f, g : \mathfrak{P}_n \to \mathfrak{P}_n$ satisfy
$g(f(\emptyset)) = \emptyset$, then $\Phi^f_g$ contains the graph of a bijection
$\phi : \mathfrak{P}_n^* \simeq \mathfrak{P}_n^*$. -/
theorem exists_bijection_subset_inducedCorr {n : ℕ}
    {f g : Finset (Fin n) → Finset (Fin n)} (hgf : g (f ∅) = ∅) :
    ∃ φ : NonemptyFinSubset n ≃ NonemptyFinSubset n, ∀ x : NonemptyFinSubset n,
      (x, φ x) ∈ inducedCorr f g :=
  hall_bijective_of_card_eq rfl (inducedCorr f g) (card_le_finCorrImage_inducedCorr hgf)

/-! ### Lemmas 3.2 and 3.3: antitone rearrangement bounds -/

/-- Lemma 3.2: if $c_0 \ge c_1$ and $d_0 \ge d_1$, then
$\max(|c_0 - d_0|, |c_1 - d_1|) \le \max(|c_0 - d_1|, |c_1 - d_0|)$. -/
theorem max_abs_sub_le_swap {c₀ c₁ d₀ d₁ : ℝ} (hc : c₁ ≤ c₀) (hd : d₁ ≤ d₀) :
    max |c₀ - d₀| |c₁ - d₁| ≤ max |c₀ - d₁| |c₁ - d₀| := by
  have h1 : |c₀ - d₁| ≤ max |c₀ - d₁| |c₁ - d₀| := le_max_left _ _
  have h2 : |c₁ - d₀| ≤ max |c₀ - d₁| |c₁ - d₀| := le_max_right _ _
  rw [max_le_iff]
  constructor
  · rw [abs_le]
    constructor <;> linarith [le_abs_self (c₀ - d₁), neg_le_abs (c₀ - d₁),
      le_abs_self (c₁ - d₀), neg_le_abs (c₁ - d₀)]
  · rw [abs_le]
    constructor <;> linarith [le_abs_self (c₀ - d₁), neg_le_abs (c₀ - d₁),
      le_abs_self (c₁ - d₀), neg_le_abs (c₁ - d₀)]

private def partialSortPerm {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    (m : ℕ) → m ≤ M → Equiv.Perm (Fin M)
  | 0, _ => σ
  | m + 1, hm =>
      let τ := partialSortPerm σ m (Nat.le_of_lt hm)
      Equiv.swap ⟨m, hm⟩ (τ ⟨m, hm⟩) * τ

private lemma partialSortPerm_fix {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    ∀ (m : ℕ) (hm : m ≤ M) (k : Fin M), (k : ℕ) < m → partialSortPerm σ m hm k = k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, hm, k, hk => by
      have ih := partialSortPerm_fix σ m (Nat.le_of_lt hm)
      dsimp only [partialSortPerm, Equiv.Perm.coe_mul, Function.comp_apply]
      set τ := partialSortPerm σ m (Nat.le_of_lt hm)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hτk : τ k = k := ih k hlt
        rw [hτk]
        have hne1 : k ≠ ⟨m, hm⟩ := fun h ↦ by simp [h] at hlt
        have hne2 : k ≠ τ ⟨m, hm⟩ := fun h ↦ hne1 (τ.injective (by rw [hτk, h]))
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · have hkeq : k = ⟨m, hm⟩ := Fin.ext heq
        rw [hkeq]
        exact Equiv.swap_apply_right _ _

private lemma partialSortPerm_le_index {M : ℕ} (σ : Equiv.Perm (Fin M)) {m : ℕ} (hm : m < M) :
    m ≤ (partialSortPerm σ m (Nat.le_of_lt hm) ⟨m, hm⟩ : ℕ) := by
  by_contra hlt
  push Not at hlt
  set τ := partialSortPerm σ m (Nat.le_of_lt hm)
  have hfix : τ (τ ⟨m, hm⟩) = τ ⟨m, hm⟩ := partialSortPerm_fix σ m (Nat.le_of_lt hm) _ hlt
  have heq : τ ⟨m, hm⟩ = ⟨m, hm⟩ := τ.injective hfix
  simp [heq] at hlt

private lemma partialSortPerm_symm_le_index {M : ℕ} (σ : Equiv.Perm (Fin M)) {m : ℕ} (hm : m < M) :
    m ≤ ((partialSortPerm σ m (Nat.le_of_lt hm)).symm ⟨m, hm⟩ : ℕ) := by
  by_contra hlt
  push Not at hlt
  set τ := partialSortPerm σ m (Nat.le_of_lt hm)
  have hfix : τ (τ.symm ⟨m, hm⟩) = τ.symm ⟨m, hm⟩ :=
    partialSortPerm_fix σ m (Nat.le_of_lt hm) _ hlt
  rw [Equiv.apply_symm_apply] at hfix
  simp [← hfix] at hlt

private lemma partialSortPerm_step_le {M : ℕ} {c d : Fin M → ℝ}
    (hc : Antitone c) (hd : Antitone d) (σ : Equiv.Perm (Fin M)) {m : ℕ} (hm : m < M) :
    (⨆ k : Fin M, |c k - d (partialSortPerm σ (m + 1) hm k)|) ≤
      ⨆ k : Fin M, |c k - d (partialSortPerm σ m (Nat.le_of_lt hm) k)| := by
  let _ : Nonempty (Fin M) := ⟨⟨m, hm⟩⟩
  set τ := partialSortPerm σ m (Nat.le_of_lt hm)
  let i₀ : Fin M := ⟨m, hm⟩
  let j₀ : Fin M := τ i₀
  let k₀ : Fin M := τ.symm i₀
  have hle_j₀ : i₀ ≤ j₀ := Fin.le_def.mpr (partialSortPerm_le_index σ hm)
  have hle_k₀ : i₀ ≤ k₀ := Fin.le_def.mpr (partialSortPerm_symm_le_index σ hm)
  have hswap := max_abs_sub_le_swap (hc hle_k₀) (hd hle_j₀)
  have hbound_i₀ : |c i₀ - d (τ i₀)| ≤ ⨆ k : Fin M, |c k - d (τ k)| :=
    le_ciSup (f := fun k : Fin M ↦ |c k - d (τ k)|) (Set.toFinite _).bddAbove i₀
  have hbound_k₀ : |c k₀ - d (τ k₀)| ≤ ⨆ k : Fin M, |c k - d (τ k)| :=
    le_ciSup (f := fun k : Fin M ↦ |c k - d (τ k)|) (Set.toFinite _).bddAbove k₀
  have hτk₀ : τ k₀ = i₀ := Equiv.apply_symm_apply τ i₀
  rw [hτk₀] at hbound_k₀
  refine ciSup_le fun k ↦ ?_
  dsimp only [partialSortPerm, Equiv.Perm.coe_mul, Function.comp_apply]
  change |c k - d (Equiv.swap i₀ j₀ (τ k))| ≤ ⨆ r : Fin M, |c r - d (τ r)|
  by_cases hk1 : τ k = i₀
  · have hkeq : k = k₀ := ((Equiv.symm_apply_eq τ).mpr hk1.symm).symm
    rw [hk1, Equiv.swap_apply_left, hkeq]
    exact (le_max_right _ _).trans (hswap.trans (max_le hbound_i₀ hbound_k₀))
  · by_cases hk2 : τ k = j₀
    · have hkeq : k = i₀ := τ.injective hk2
      rw [hk2, Equiv.swap_apply_right, hkeq]
      exact (le_max_left _ _).trans (hswap.trans (max_le hbound_i₀ hbound_k₀))
    · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      exact le_ciSup (f := fun r : Fin M ↦ |c r - d (τ r)|) (Set.toFinite _).bddAbove k

/-- Lemma 3.3: if $c, d \in \overline{\mathbb{R}^M_+}$ are non-increasing and
$\sigma : [M] \simeq [M]$ is a bijection, then $\sup_{k \in [M]} |c_k - d_k| \le
\sup_{k \in [M]} |c_k - d_{\sigma(k)}|$. -/
theorem sup_abs_sub_le_perm {M : ℕ} {c d : Fin M → ℝ}
    (hc : Antitone c) (hd : Antitone d) (σ : Equiv.Perm (Fin M)) :
    (⨆ k : Fin M, |c k - d k|) ≤ ⨆ k : Fin M, |c k - d (σ k)| := by
  have hind : ∀ (m : ℕ) (hm : m ≤ M),
      (⨆ k : Fin M, |c k - d (partialSortPerm σ m hm k)|) ≤
        ⨆ k : Fin M, |c k - d (σ k)| := by
    intro m
    induction m with
    | zero =>
        intro _
        rfl
    | succ m ih =>
        intro hm
        exact (partialSortPerm_step_le hc hd σ hm).trans (ih (Nat.le_of_lt hm))
  have hfull := hind M le_rfl
  have hid : partialSortPerm σ M le_rfl = 1 :=
    Equiv.ext fun k ↦ partialSortPerm_fix σ M le_rfl k k.2
  rw [hid] at hfull
  simpa using hfull

/-! ### Minimum-monotone enumeration of $\mathfrak{P}_n^*$ -/

private structure RankedFinSubset (n : ℕ) where
  val : NonemptyFinSubset n

private def rankedFinSubsetEquiv (n : ℕ) : RankedFinSubset n ≃ NonemptyFinSubset n where
  toFun := RankedFinSubset.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeRankedFinSubset (n : ℕ) : Fintype (RankedFinSubset n) :=
  Fintype.ofEquiv (NonemptyFinSubset n) (rankedFinSubsetEquiv n).symm

/-- Existence of a bijection $i : \mathfrak{P}_n^* \simeq [M]$ ($M = |\mathfrak{P}_n^*|$)
ordered monotonically by minimum element: $m_0 \le m_1 \implies \min(i^{-1}(m_0)) \le
\min(i^{-1}(m_1))$. -/
theorem exists_min_monotone_equiv (n : ℕ) :
    ∃ i : NonemptyFinSubset n ≃ Fin (Fintype.card (NonemptyFinSubset n)),
      ∀ m₀ m₁ : Fin (Fintype.card (NonemptyFinSubset n)),
        m₀ ≤ m₁ → (i.symm m₀).minElem ≤ (i.symm m₁).minElem := by
  let eSet : Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) :=
    Fintype.equivFin (Finset (Fin n))
  let key : RankedFinSubset n → Fin n ×ₗ Fin (Fintype.card (Finset (Fin n))) :=
    fun x ↦ toLex (x.val.minElem, eSet x.val.1)
  have hkey_inj : Function.Injective key := by
    intro x y h
    have h2 : eSet x.val.1 = eSet y.val.1 := congrArg (fun p ↦ (ofLex p).2) h
    rcases x with ⟨⟨vx, hx⟩⟩
    rcases y with ⟨⟨vy, hy⟩⟩
    have hv : vx = vy := eSet.injective h2
    subst hv
    rfl
  let _ : LinearOrder (RankedFinSubset n) := LinearOrder.lift' key hkey_inj
  have hcard : (Finset.univ : Finset (RankedFinSubset n)).card =
      Fintype.card (NonemptyFinSubset n) := by
    rw [Finset.card_univ, Fintype.card_congr (rankedFinSubsetEquiv n)]
  let eIso : Fin (Fintype.card (NonemptyFinSubset n)) ≃o
      (Finset.univ : Finset (RankedFinSubset n)) :=
    Finset.orderIsoOfFin (Finset.univ : Finset (RankedFinSubset n)) hcard
  let e : Fin (Fintype.card (NonemptyFinSubset n)) ≃ NonemptyFinSubset n :=
    (eIso.toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)).trans (rankedFinSubsetEquiv n)
  refine ⟨e.symm, fun m₀ m₁ hm ↦ ?_⟩
  have hle : (eIso m₀).1 ≤ (eIso m₁).1 := eIso.monotone hm
  change key (eIso m₀).1 ≤ key (eIso m₁).1 at hle
  have hfst : (ofLex (key (eIso m₀).1)).1 ≤ (ofLex (key (eIso m₁).1)).1 := by
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  simpa [e, key, rankedFinSubsetEquiv] using hfst

/-- Counterexample for `n = 2` to strict minimum ordering (`ell2GHsp_20261026.tex`, line 324):
since $|\mathfrak{P}_2^*| = 3$ while minima lie in $[2] = \{0, 1\}$, no bijection
$i : \mathfrak{P}_2^* \simeq [3]$ satisfies $m_0 < m_1 \implies \min(i^{-1}(m_0)) <
\min(i^{-1}(m_1))$. -/
theorem not_exists_strict_min_equiv_two :
    ¬ ∃ i : NonemptyFinSubset 2 ≃ Fin (Fintype.card (NonemptyFinSubset 2)),
      ∀ m₀ m₁ : Fin (Fintype.card (NonemptyFinSubset 2)),
        m₀ < m₁ → (i.symm m₀).minElem < (i.symm m₁).minElem := by
  rintro ⟨i, hi⟩
  have hcard : Fintype.card (NonemptyFinSubset 2) = 3 := by
    rw [card_nonemptyFinSubset 2]
    norm_num
  let m₀ : Fin (Fintype.card (NonemptyFinSubset 2)) := ⟨0, by omega⟩
  let m₁ : Fin (Fintype.card (NonemptyFinSubset 2)) := ⟨1, by omega⟩
  let m₂ : Fin (Fintype.card (NonemptyFinSubset 2)) := ⟨2, by omega⟩
  have h01 : (i.symm m₀).minElem < (i.symm m₁).minElem := hi m₀ m₁ (by simp [m₀, m₁])
  have h12 : (i.symm m₁).minElem < (i.symm m₂).minElem := hi m₁ m₂ (by simp [m₁, m₂])
  have h0 : ((i.symm m₀).minElem : ℕ) < 2 := (i.symm m₀).minElem.2
  have h2 : ((i.symm m₂).minElem : ℕ) < 2 := (i.symm m₂).minElem.2
  change ((i.symm m₀).minElem : ℕ) < ((i.symm m₁).minElem : ℕ) at h01
  change ((i.symm m₁).minElem : ℕ) < ((i.symm m₂).minElem : ℕ) at h12
  omega

/-- General counterexample for all $n \ge 2$ (`ell2GHsp_20261026.tex`, line 324): since
$|\mathfrak{P}_n^*| = 2^n - 1 > n$ for $n \ge 2$ while minima lie in $[n]$, no bijection
$i : \mathfrak{P}_n^* \simeq [M]$ satisfies $m_0 < m_1 \implies \min(i^{-1}(m_0)) <
\min(i^{-1}(m_1))$. -/
theorem not_exists_strict_min_equiv_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ i : NonemptyFinSubset n ≃ Fin (Fintype.card (NonemptyFinSubset n)),
      ∀ m₀ m₁ : Fin (Fintype.card (NonemptyFinSubset n)),
        m₀ < m₁ → (i.symm m₀).minElem < (i.symm m₁).minElem := by
  rintro ⟨i, hi⟩
  let f : Fin (Fintype.card (NonemptyFinSubset n)) → Fin n := fun m ↦ (i.symm m).minElem
  have hf_strict : StrictMono f := fun _ _ h ↦ hi _ _ h
  have hle : Fintype.card (Fin (Fintype.card (NonemptyFinSubset n))) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hf_strict.injective
  rw [Fintype.card_fin, Fintype.card_fin, card_nonemptyFinSubset n] at hle
  have hpow : ∀ m : ℕ, 2 ≤ m → m + 1 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with hk | hk
      · have hk1 : k = 1 := by omega
        subst hk1
        norm_num
      · have ihk := ih (by omega)
        rw [Nat.pow_succ]
        omega
  have hlt := hpow n hn
  omega

end Papers.arxiv_2610_34727
